/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Encode
public import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Multi
public import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Single
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Sim
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.AddressSpace.StepSimRename
import CslibFrontier.DataStructure.WordRAM.AddressSpace.RegisterReduce
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Deterministic word-size adjustment for three-address-space data structures

This module lifts a deterministic three-address-space word-RAM data-structure implementation
(`Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl`) running at uniform CPU and port
width `w₁` over `wordBasis isExact` (either `Basis.exact` or `Basis.standard`) to a uniform
exact-basis implementation running at target CPU and port width `w₂` with `3 ≤ w₂` (implied by the
`4`-word initialization header fit), and with `w₁ ≤ C * w₂` and `Fits w₂ w₁` whenever `w₂ < w₁`.
Compose with `StateTransitionImpl.toStandard` to target `Basis.standard`.

A single compiled `DSCode` (`adjustDSCode isExact C P`) handles both the growing (`w₁ ≤ w₂`) and
shrinking (`w₂ < w₁`) regimes without depending on `w₁`, `w₂`, or the certificate. Because every
call starts from `Data.init` (all registers zeroed), the wrapper reads `w₁` from `.input[0]` and
`w₂` via `Op.addressSpaceWidth` on `.input`, branches on `w₂ < w₁` between `compileMulti` and
`compileSingle`, clears the two dispatch registers back to `0`, loads the logical width and port
frontiers from a compact header, runs the compiled body, and persists the updated logical `.state`
frontier when `rm = .full`.

## Port and header layout

* `.state` is packed above `stateBase rm`: `0` for `.fixed` (zero header slack) and `1` for `.full`
  (slot `0` persists the logical source `.state` frontier across calls because registers reset to
  `0` and `packedWords · w₁ w₂` is not injective when `w₁ < w₂`). In both modes the adjusted
  `initFrontier` is `packedWords cert.initFrontier w₁ w₂` (preserving `initFrontier = 0` for
  empty-start `.full` certificates): when `rm = .full`, `initCode` first grows one zero-initialized
  `.state` cell (`2` steps, via `growZeroPrefix`) before dispatching, while `initPeak`,
  `spaceBound`, and `peakSpaceBound` include `stateBase rm`.
* `.input` carries a `3`- or `4`-word header (`inputBase readState`) holding
  `[w₁, inLen, outLen]`, plus `stLen` carrying `cert.initFrontier` at slot `3` when
  `readState = true` (always for `initCode`, and for `opCode` when `rm = .fixed`). The `4`-word
  initialization header requires `Fits w₂ (4 + packedWords ...)`, which implies `3 ≤ w₂`. Header
  entries in `packInput` are clamped to `2 ^ w₂ - 1` so `initInput_bounded` and `encodeOp_bounded`
  hold unconditionally once `0 < w₂`, and the clamp is the identity under the fit guards.
* `.output` is packed at base `0` with frontier `packedWords outLen w₁ w₂`. Because both `.input`
  and `.output` are tightly bit-packed, full-width `w₁`-bit inputs and outputs transfer losslessly
  even when `w₂ < w₁`.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.stateBase`,
  `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.opReadState`,
  `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.inputBase`: per-mode header-size and
  state-length source selectors.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.packInput`,
  `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.packState`,
  `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.unpackState`: computable packed `.input` and
  `.state` encoders and logical `.state` decoder.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.PackedPortFits`: target-width fit condition
  covering both the packed port frontier and (when `w₁ < w₂`) the logical port length.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.PackedStateInv`: canonical packed `.state`
  invariant pairing a `w₂`-bit logical-frontier fit with `packState`/`unpackState` round-tripping.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustRegs`,
  `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustStepFactor`,
  `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustCallOverhead`: target register count,
  per-source-step dilation factor, and constant per-call wrapper overhead (independent of `r`, `C`,
  `w₁`, and `w₂`).
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustDSCodeWith`,
  `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustDSCode`: parameterized and deterministic
  uniform word-size-adjusted `DSCode` wrappers dispatching at runtime between a multi-limb arm
  (`compileMulti` for `adjustDSCode`) and `compileSingle`.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustDSSimWith`,
  `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustDSSim`: computable parameterized and
  strict (`q = 0`) deterministic `DSSim` certificates backing `adjustDSCodeWith` and `adjustDSCode`
  (with `Halts` guards when `w₂ < w₁` in the deterministic specialization).
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustStateTransition`: computable
  universe-polymorphic `StateTransitionImpl` reduction from width `w₁` to width `w₂` via
  `adjustDSSim` and `DSSim.liftDet`, parametric in `rm : ResizeMode` and `isExact : Bool`.

The shared layout and fit helpers `portIdx`, `portIdx_injective`, `callBase`, `MultiArmSim`,
`fits_src_and_tgt`, and `two_lt_of_initIn_fit` are also exported so sibling multi-limb compilers
(such as randomized word-size adjustment) instantiate `adjustDSCodeWith` and `adjustDSSimWith`.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.WordSize

open scoped ENNReal
open Cslib.Program (Contains)
open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore Basis Cond Fits ResizeMode
  fits_self fits_zero)
open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.WordSize
open Cslib.WordRAM.WordSize.AddressSpace
open Cslib.DataStructure (StateTransitionSpec)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.WordRAM.AddressSpace.RegisterReduce (growZeroPrefix)
open Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce (growZeroPrefix_callStore_execPeak)

universe u v z

/-! ## Port layout, packed bank adapters, and fit predicates -/

/-- Canonical index of each `ThreeAddressSpacePort` in the three logical-frontier slots. -/
@[expose] def portIdx : ThreeAddressSpacePort → Fin 3
  | .state => 0
  | .input => 1
  | .output => 2

/-- `portIdx` assigns distinct slots to distinct ports. -/
theorem portIdx_injective : Function.Injective portIdx := by
  rintro (_ | _ | _) (_ | _ | _) h <;> cases h <;> rfl

private theorem portIdx_mem_range (q : Fin 3) : q ∈ Set.range portIdx := by
  fin_cases q
  · exact ⟨.state, rfl⟩
  · exact ⟨.input, rfl⟩
  · exact ⟨.output, rfl⟩

/-- Number of reserved header words at the front of the packed `.state` address space: `0` for
`.fixed` (zero slack) and `1` for `.full` (storing the persistent logical source frontier). -/
@[expose] def stateBase : ResizeMode → ℕ
  | .fixed => 0
  | .full => 1

/-- Whether `opCode` reads the logical `.state` frontier from `.input[3]` (`true` for `.fixed`)
rather than from `.state[0]` (`false` for `.full`). -/
@[expose] def opReadState : ResizeMode → Bool
  | .fixed => true
  | .full => false

/-- Number of reserved header words at the front of the packed `.input` address space: `4` when
`readState = true` and `3` when `readState = false`. -/
@[expose] def inputBase (readState : Bool) : ℕ :=
  if readState then 4 else 3

private theorem three_le_inputBase (readState : Bool) : 3 ≤ inputBase readState := by
  cases readState <;> decide

/-- Per-port header offset in the packed target store for a single wrapped call. -/
@[expose] def callBase (rm : ResizeMode) (readState : Bool) : ThreeAddressSpacePort → ℕ
  | .state => stateBase rm
  | .input => inputBase readState
  | .output => 0

/-- Pack a source `.input` bank above its `inputBase readState`-word header
`[w₁, inp.frontier, outLen]` (plus `stLen` at slot `3` when `readState = true`), clamping each
header word to `2 ^ w₂ - 1` so boundedness holds whenever `0 < w₂`. -/
@[expose] def packInput (readState : Bool) (w₁ w₂ outLen stLen : ℕ)
    (inp : Cslib.WordRAM.AddressSpace) : Cslib.WordRAM.AddressSpace :=
  packAddressSpace (inputBase readState) w₁ w₂
    (fun k => min (if k = 0 then w₁ else if k = 1 then inp.frontier
      else if k = 2 then outLen else stLen) (2 ^ w₂ - 1)) inp

/-- Pack a source `.state` bank above `stateBase rm`, storing `st.frontier` at slot `0` when
`rm = .full`. -/
@[expose] def packState (rm : ResizeMode) (w₁ w₂ : ℕ) (st : Cslib.WordRAM.AddressSpace) :
    Cslib.WordRAM.AddressSpace :=
  packAddressSpace (stateBase rm) w₁ w₂ (fun _ => st.frontier) st

/-- Unpack the logical source `.state` bank from a packed `.state` bank `st'`, reading the logical
frontier from `initFr` when `rm = .fixed` and from the header cell `st'.mem 0` when `rm = .full`. -/
@[expose] def unpackState (rm : ResizeMode) (w₁ w₂ initFr : ℕ)
    (st' : Cslib.WordRAM.AddressSpace) : Cslib.WordRAM.AddressSpace :=
  unpackAddressSpace (stateBase rm) w₁ w₂
    (match rm with | .fixed => initFr | .full => st'.mem 0) st'

/-- Target-width fit condition for a packed port of logical length `len` anchored at `base`: the
packed frontier fits in `w₂` bits, and in the growing regime `w₁ < w₂` the logical length `len`
itself fits in `w₂` bits (automatic when `w₂ ≤ w₁` and `0 < w₂`). -/
@[expose] def PackedPortFits (base w₁ w₂ len : ℕ) : Prop :=
  Fits w₂ (base + packedWords len w₁ w₂) ∧ (w₁ < w₂ → Fits w₂ len)

/-- Canonical packed `.state` invariant: the logical frontier decoded by `unpackState` fits in `w₂`
bits, and `st'` equals `packState` applied to its `unpackState` decoding. When `0 < w₂`, this fixes
width `w₂`, frontier `stateBase rm + packedWords len w₁ w₂`, boundedness, zero trailing and
above-frontier bits, and (for `rm = .full`) the persistent logical frontier in slot `0`. -/
@[expose] def PackedStateInv (rm : ResizeMode) (w₁ w₂ initFr : ℕ)
    (st' : Cslib.WordRAM.AddressSpace) : Prop :=
  let st := unpackState rm w₁ w₂ initFr st'
  Fits w₂ st.frontier ∧ st' = packState rm w₁ w₂ st

private theorem PackedStateInv.bounded {rm : ResizeMode} {w₁ w₂ initFr : ℕ}
    {st' : Cslib.WordRAM.AddressSpace} (hw₂ : 0 < w₂)
    (h : PackedStateInv rm w₁ w₂ initFr st') : st'.Bounded :=
  (congrArg Cslib.WordRAM.AddressSpace.Bounded h.2).mpr
    (packAddressSpace_bounded hw₂ fun _ _ => h.1)

private theorem live_fits {w₁ : ℕ} {b : Cslib.WordRAM.AddressSpace}
    (hb : b.Bounded) (hw : b.width = w₁) : ∀ i < b.frontier, Fits w₁ (b.mem i) :=
  fun i hi => hw ▸ hb.1 i hi

private theorem fits_len_of_packedPortFits {base w₁ w₂ len : ℕ} (hw₂ : 0 < w₂)
    (h : PackedPortFits base w₁ w₂ len) : Fits w₂ len := by
  rcases lt_or_ge w₁ w₂ with hlt | hge
  · exact h.2 hlt
  · have hle := le_packedWords_of_le (S := len) hw₂ hge
    have hf := h.1
    fits

/-- Derive both source-width and target-width fits for `S` from a packed target-width fit and a
growing-regime (`w₁ < w₂`) source-width fit guard. -/
theorem fits_src_and_tgt {base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    (hfit : Fits w₂ (base + packedWords S w₁ w₂)) (hg : w₁ < w₂ → Fits w₁ S) :
    Fits w₁ S ∧ Fits w₂ S := by
  have ht : Fits w₂ S := fits_len_of_packedPortFits hw₂ ⟨hfit, fun h => (hg h).mono h.le⟩
  exact ⟨(lt_or_ge w₁ w₂).elim hg ht.mono, ht⟩

/-- Fitting the `4`-word initialization `.input` header in `w₂` bits implies `2 < w₂`. -/
theorem two_lt_of_initIn_fit {w₁ w₂ n : ℕ}
    (h : PackedPortFits (inputBase true) w₁ w₂ n) : 2 < w₂ :=
  h.1.lt_of_pow_le (k := 2) (Nat.le_add_right 4 _)

private theorem min_mask_eq {w₂ v : ℕ} (hv : Fits w₂ v) : min v (2 ^ w₂ - 1) = v :=
  Nat.min_eq_left (Nat.le_sub_one_of_lt hv)

private theorem packInput_bounded {readState : Bool} {w₁ w₂ outLen stLen : ℕ}
    {inp : Cslib.WordRAM.AddressSpace} (hw₂ : 0 < w₂) :
    (packInput readState w₁ w₂ outLen stLen inp).Bounded :=
  packAddressSpace_bounded hw₂ fun _ _ =>
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos w₂) Nat.zero_lt_one)

private theorem unpackState_packState {rm : ResizeMode} {w₁ w₂ initFr : ℕ}
    {st : Cslib.WordRAM.AddressSpace} (hw₂ : 0 < w₂) (hb : st.Bounded) (hw : st.width = w₁)
    (hfix : rm = .fixed → st.frontier = initFr) :
    unpackState rm w₁ w₂ initFr (packState rm w₁ w₂ st) = st := by
  have hpk : unpackAddressSpace (stateBase rm) w₁ w₂ st.frontier (packState rm w₁ w₂ st) = st :=
    unpackAddressSpace_of_packed hb.2 hw (packAddressSpace_packed _ hw₂ (live_fits hb hw))
  cases rm <;> dsimp only [unpackState]
  · rwa [← hfix rfl]
  · rwa [show (packState .full w₁ w₂ st).mem 0 = st.frontier from
      packAddressSpace_mem_lt _ hw₂ Nat.zero_lt_one]

/-! ## Register count, step bounds, and uniform wrapper -/

/-- Target register count accommodating both the growing single-word compiler (`asSingleRegs r 3`)
and the multi-limb compiler with `3 * cap` limbs per source register
(`asMultiRegs r (3 * cap) 3`). -/
abbrev adjustRegs (r cap : ℕ) : ℕ :=
  max (asSingleRegs r 3) (asMultiRegs r (3 * cap) 3)

/-- Per-source-step instruction dilation factor of `adjustDSCode`. -/
abbrev adjustStepFactor (C w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then asSingleStepFactor else asMultiStepFactor C maxBits

/-- Additive per-call instruction overhead of `adjustDSCode`, independent of `r`, `C`, `w₁`, and
`w₂`: `2` dispatch reads, up to `2` branch steps, `2` dispatch-register clears, `8` (or `7` when
`readState = false`) header-load steps, `stateBase rm` trailing state-frontier store steps, and
(when `readState = true` and `rm = .full`, i.e. `.full` initialization) `2` leading steps
(`growZeroCost 1`) to grow one zero-initialized `.state` cell and clear scratch register `1`. -/
@[expose] def adjustCallOverhead (rm : ResizeMode) (readState : Bool) : ℕ :=
  (if readState then 14 + 2 * stateBase rm else 13) + stateBase rm

private structure HeaderLayout (R : ℕ) where
  addr : Fin R
  wReg : Fin R
  stReg : Fin R
  inReg : Fin R
  outReg : Fin R
  lt_aw : addr.val < wReg.val
  lt_ws : wReg.val < stReg.val
  lt_si : stReg.val < inReg.val
  lt_io : inReg.val < outReg.val

private def singleLayout (r : ℕ) : HeaderLayout (asSingleRegs r 3) where
  addr := asSingleBaseReg r 3
  wReg := asSingleWidthReg r 3
  stReg := asSingleSizeReg r 3 0
  inReg := asSingleSizeReg r 3 1
  outReg := asSingleSizeReg r 3 2
  lt_aw := by simp [asSingleBaseReg, asSingleWidthReg]
  lt_ws := by
    simp only [asSingleWidthReg, asSingleEmbed, Fin.val_castAdd, singleWidthReg, singleRegs,
      Fin.val_zero]
    omega
  lt_si := by simp
  lt_io := by simp

private def multiLayout (r d : ℕ) : HeaderLayout (asMultiRegs r d 3) where
  addr := asMultiBaseReg r d 3
  wReg := asMultiWidthReg r d 3
  stReg := asMultiSizeReg r d 3 0
  inReg := asMultiSizeReg r d 3 1
  outReg := asMultiSizeReg r d 3 2
  lt_aw := by simp [asMultiBaseReg, asMultiWidthReg]
  lt_ws := by fin_index [asMultiWidthReg, multiWidthReg, multiRegs, multiScratchCount]
  lt_si := by simp
  lt_io := by simp

private def loadAt {σ : AddressSpaceSig ThreeAddressSpacePort} {R : ℕ}
    (addr dst : Fin R) (t : ThreeAddressSpacePort) (idx : ℕ) : Code σ .exact R :=
  .seq (.op (.const addr idx)) (.op (.load dst t addr))

private def loadHeaderCode {rm : ResizeMode} {R : ℕ} (readState : Bool) (L : HeaderLayout R) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .exact R :=
  .seq (.op (.load L.wReg .input L.addr)) <|
  .seq (loadAt L.addr L.inReg .input 1) <|
  .seq (loadAt L.addr L.outReg .input 2) <|
  if readState then
    .seq (loadAt L.addr L.stReg .input 3) (.op (.const L.addr 0))
  else
    loadAt L.addr L.stReg .state 0

private def initStateHeaderCode {B : Basis} {R : ℕ} (rm : ResizeMode) (hle : 2 ≤ R) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) B R :=
  match rm with
  | .fixed => .skip
  | .full => (growZeroPrefix .state rfl 1).rename (Fin.castLE hle)

private def storeStateLenCode {R : ℕ} (rm : ResizeMode) (addr stReg : Fin R) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .exact R :=
  match rm with
  | .fixed => .skip
  | .full => .op (.store .state rfl addr stReg)

private def wrapArm {R : ℕ} (rm : ResizeMode) (readState : Bool) (L : HeaderLayout R)
    (body : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact R) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .exact R :=
  .seq (loadHeaderCode readState L) (.seq body (storeStateLenCode rm L.addr L.stReg))

private abbrev dispReg0 (r cap : ℕ) : Fin (adjustRegs r cap) :=
  ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ (r + 16)) (le_max_left _ _)⟩

private abbrev dispReg1 (r cap : ℕ) : Fin (adjustRegs r cap) :=
  ⟨1, lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ (r + 15))) (le_max_left _ _)⟩

private def resetAndRun {rm : ResizeMode} {r cap R : ℕ} (hle : R ≤ adjustRegs r cap)
    (arm : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact R) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (adjustRegs r cap) :=
  .seq (.op (.const (dispReg0 r cap) 0)) <|
  .seq (.op (.const (dispReg1 r cap) 0)) <|
  arm.rename (Fin.castLE hle)

private def wrapFromInit {r cap : ℕ} (rm : ResizeMode) (readState : Bool)
    (cSingle : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (asSingleRegs r 3))
    (cMulti : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (asMultiRegs r (3 * cap) 3)) :
    Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (adjustRegs r cap) :=
  .seq (.op (.load (dispReg0 r cap) .input (dispReg0 r cap))) <|
  .seq (.op (.addressSpaceWidth (dispReg1 r cap) .input)) <|
  .branch (.lt (dispReg1 r cap) (dispReg0 r cap))
    (resetAndRun (le_max_right _ _) (wrapArm rm readState (multiLayout r (3 * cap)) cMulti))
    (resetAndRun (le_max_left _ _) (wrapArm rm readState (singleLayout r) cSingle))

/-- Compile a `DSCode` over `wordBasis isExact` into a uniform exact-basis `DSCode` dispatching at
runtime on `w₂ < w₁` between `compileMultiArm` (with `3 * cap` limbs per register) and
`compileSingle`. When `rm = .full`, `initCode` first grows one zero-initialized `.state` cell so
callers start with `packedWords initFrontier w₁ w₂` cells. Independent of `w₁`, `w₂`, and any
implementation certificate. -/
def adjustDSCodeWith (isExact : Bool) (cap : ℕ) {rm : ResizeMode} {r : ℕ}
    (compileMultiArm : (readState : Bool) →
      Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r →
      Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (asMultiRegs r (3 * cap) 3))
    (P : DSCode rm (wordBasis isExact) r) : DSCode rm .exact (adjustRegs r cap) where
  initCode :=
    .seq (initStateHeaderCode rm (dispReg1 r cap).isLt) <|
      wrapFromInit rm true
        (compileSingle isExact portIdx (callBase rm true) P.initCode)
        (compileMultiArm true P.initCode)
  opCode := wrapFromInit rm (opReadState rm)
    (compileSingle isExact portIdx (callBase rm (opReadState rm)) P.opCode)
    (compileMultiArm (opReadState rm) P.opCode)

/-- Deterministic specialization of `adjustDSCodeWith` using `compileMulti` (`3 * C` limbs per
register). Independent of `w₁`, `w₂`, and any `StateTransitionImpl` certificate. -/
@[expose] def adjustDSCode (isExact : Bool) (C : ℕ) {rm : ResizeMode} {r : ℕ}
    (P : DSCode rm (wordBasis isExact) r) : DSCode rm .exact (adjustRegs r C) :=
  adjustDSCodeWith isExact C
    (fun readState => compileMulti isExact C portIdx (callBase rm readState)) P

/-! ## Wrapper correctness -/

private def HeaderLoaded {R : ℕ} (L : HeaderLayout R) (w₁ w₂ : ℕ)
    (store : AddressSpaceStore ThreeAddressSpacePort) (stLen inLen outLen : ℕ)
    (u : Data ThreeAddressSpacePort R) : Prop :=
  u.Bounded w₂ ∧ u.addressSpaces = store ∧
    u.regs L.wReg = w₁ ∧ u.regs L.stReg = stLen ∧
    u.regs L.inReg = inLen ∧ u.regs L.outReg = outLen ∧
    ∀ j : Fin R, j.val ≠ L.wReg.val → j.val ≠ L.stReg.val →
      j.val ≠ L.inReg.val → j.val ≠ L.outReg.val → u.regs j = 0

private theorem loadAt_exec {σ : AddressSpaceSig ThreeAddressSpacePort} {R w₂ idx : ℕ}
    {addr dst : Fin R} {t : ThreeAddressSpacePort} {x : Data ThreeAddressSpacePort R}
    (hidx : Fits w₂ idx) (hlt : idx < (x.addressSpaces t).frontier)
    (hv : Fits w₂ ((x.addressSpaces t).mem idx)) :
    CodeExecPeak (σ := σ) (B := .exact) w₂ (loadAt addr dst t idx) x
      (fun z pk => z = (x.set addr idx).set dst ((x.addressSpaces t).mem idx) ∧
        ∀ p, pk p = (x.addressSpaces p).frontier) 2 := by
  have hld := CodeExecPeak.load (σ := σ) (B := .exact) (w := w₂) (x := x.set addr idx)
    (d := dst) (a := addr) (t := t)
    (by simpa [Data.set] using hlt) (by simpa [Data.set] using hv)
  simpa [loadAt, Data.set] using
    CodeExecPeak.seq_eq_same (CodeExecPeak.const hidx) (fun _ => le_rfl) hld

private theorem loadHeaderCode_exec {rm : ResizeMode} {R w₂ : ℕ} (readState : Bool)
    (L : HeaderLayout R) {store : AddressSpaceStore ThreeAddressSpacePort}
    (hw₂ : 2 ≤ w₂) (hsb : store.Bounded) (hsw : ∀ p, (store p).width = w₂)
    (hinFr : inputBase readState ≤ (store .input).frontier)
    (hstFr : readState = false → 0 < (store .state).frontier) :
    ∃ u : Data ThreeAddressSpacePort R,
      CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite rm)) w₂
        (loadHeaderCode readState L) (.init store)
        (fun z pk => z = u ∧ ∀ p, pk p = (store p).frontier) (if readState then 8 else 7) ∧
      HeaderLoaded L ((store .input).mem 0) w₂ store
        (if readState then (store .input).mem 3 else (store .state).mem 0)
        ((store .input).mem 1) ((store .input).mem 2) u := by
  rcases L with ⟨addr, wReg, stReg, inReg, outReg, haw, hws, hsi, hio⟩
  have hmf (p : ThreeAddressSpacePort) (a : ℕ) : Fits w₂ ((store p).mem a) :=
    hsw p ▸ (hsb p).mem_fits a
  have h3 : Fits w₂ 3 :=
    lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw₂)
  have hin3 : 3 ≤ (store .input).frontier := (three_le_inputBase readState).trans hinFr
  let x0 : Data ThreeAddressSpacePort R := Data.init store
  let x1 := x0.set wReg ((store .input).mem 0)
  let x2 := (x1.set addr 1).set inReg ((store .input).mem 1)
  let x3 := (x2.set addr 2).set outReg ((store .input).mem 2)
  let u := (x3.set addr 0).set stReg
    (if readState then (store .input).mem 3 else (store .state).mem 0)
  have e0 := CodeExecPeak.load (σ := ThreeAddressSpaceSig (.readWrite rm)) (B := .exact)
    (w := w₂) (x := x0) (d := wReg) (a := addr) (t := .input)
    (show 0 < (store .input).frontier by omega) (hmf .input 0)
  have e1 := loadAt_exec (σ := ThreeAddressSpaceSig (.readWrite rm)) (x := x1)
    (addr := addr) (dst := inReg) (t := .input) (by fits)
    (show 1 < (store .input).frontier by omega) (hmf .input 1)
  have e2 := loadAt_exec (σ := ThreeAddressSpaceSig (.readWrite rm)) (x := x2)
    (addr := addr) (dst := outReg) (t := .input) (by fits)
    (show 2 < (store .input).frontier by omega) (hmf .input 2)
  have etail : CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite rm)) w₂
      (if readState then .seq (loadAt addr stReg .input 3) (.op (.const addr 0))
        else loadAt addr stReg .state 0) x3
      (fun z pk => z = u ∧ ∀ p, pk p = (store p).frontier) (if readState then 3 else 2) := by
    cases readState with
    | true =>
      have hin4 : 3 < (store .input).frontier := by
        simp only [inputBase, ↓reduceIte] at hinFr
        omega
      have e3 := loadAt_exec (σ := ThreeAddressSpaceSig (.readWrite rm)) (x := x3)
        (addr := addr) (dst := stReg) (t := .input) h3 hin4 (hmf .input 3)
      have hcomm : ((x3.set addr 3).set stReg ((store .input).mem 3)).set addr 0 = u :=
        Data.ext (by
          simp only [u, Data.set, ↓reduceIte]
          rw [Function.update_comm (Fin.ne_of_lt (haw.trans hws)).symm, Function.update_idem]) rfl
      exact (CodeExecPeak.seq_eq_same e3 (fun _ => le_rfl)
        (CodeExecPeak.const (d := addr) (fits_zero w₂))).mono
        (fun _ _ ⟨hz, hpk⟩ => ⟨hz.trans hcomm, hpk⟩) le_rfl
    | false => exact loadAt_exec (x := x3) (fits_zero w₂) (hstFr rfl) (hmf .state 0)
  have hrun := (CodeExecPeak.seq_eq_same e0 (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e1 (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e2 (fun _ => le_rfl) etail).mono_bound
    (b₂ := if readState then 8 else 7) (by cases readState <;> decide)
  obtain ⟨_, _, ⟨rfl, _⟩, hub⟩ := (hrun.post_bounded (Data.bounded_init w₂ hsb)).exists_post
  refine ⟨u, hrun, hub, rfl, ?_, ?_, ?_, ?_, fun j hw hs hi ho => ?_⟩
  · update_simp [u, x3, x2, x1, x0, Data.set, Data.init]
  · update_simp [u, Data.set]
  · update_simp [u, x3, x2, Data.set]
  · update_simp [u, x3, Data.set]
  · have hw' : j ≠ wReg := Fin.ne_of_val_ne hw
    have hs' : j ≠ stReg := Fin.ne_of_val_ne hs
    have hi' : j ≠ inReg := Fin.ne_of_val_ne hi
    have ho' : j ≠ outReg := Fin.ne_of_val_ne ho
    rcases eq_or_ne j addr with rfl | hja
    · update_simp [u, Data.set]
    · update_simp [u, x3, x2, x1, x0, Data.set, Data.init]

private theorem initStateHeaderCode_exec {B : Basis} {R w m : ℕ} (rm : ResizeMode)
    (hle : 2 ≤ R) (inp : Cslib.WordRAM.AddressSpace) (outLen : ℕ)
    (hfit : Fits w (stateBase rm + m)) :
    let dst : Data ThreeAddressSpacePort R :=
      .init (callStore (zeroAddressSpace w (stateBase rm + m)) inp w outLen)
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite rm)) (B := B) w
      (initStateHeaderCode rm hle)
      (.init (callStore (zeroAddressSpace w m) inp w outLen))
      (fun z pk => z = dst ∧ ∀ p, pk p ≤ (dst.addressSpaces p).frontier)
      (2 * stateBase rm) := by
  cases rm with
  | fixed =>
    dsimp only [initStateHeaderCode, stateBase]
    rw [Nat.zero_add]
    exact .skip ⟨rfl, fun _ => le_rfl⟩
  | full =>
    dsimp only [initStateHeaderCode, stateBase] at hfit ⊢
    have hg := growZeroPrefix_callStore_execPeak (B := B) (r := 1) (w := w) (stateWidth := w)
      (initFrontier := m) (outWidth := w) (initOutLen := outLen) inp
      (fun _ => Nat.add_comm 1 m ▸ hfit)
    dsimp only at hg
    rw [Nat.add_comm m 1] at hg
    have hren := CodeExecPeak.rename_eq
      (x := Data.init (callStore (zeroAddressSpace w m) inp w outLen))
      (Fin.castLE_injective hle) hg
    refine hren.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz.trans ?_, hp⟩) le_rfl
    exact Data.ext (funext fun _ => by simp [Data.extend, Data.init]) rfl

private theorem storeStateLenCode_exec {R w₁ w₂ : ℕ} (rm : ResizeMode)
    {addr stReg : Fin R} {hdr : ℕ → ℕ} {yst : Cslib.WordRAM.AddressSpace}
    {z : Data ThreeAddressSpacePort R} (hw₂ : 0 < w₂) (hzb : z.Bounded w₂)
    (haddr : z.regs addr = 0) (hst : z.regs stReg = yst.frontier)
    (hyst : ∀ i < yst.frontier, Fits w₁ (yst.mem i))
    (hzst : z.addressSpaces .state = packAddressSpace (stateBase rm) w₁ w₂ hdr yst) :
    ∃ z' : Data ThreeAddressSpacePort R,
      CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite rm)) w₂
        (storeStateLenCode rm addr stReg) z
        (fun v pk => v = z' ∧ ∀ p, pk p = (z.addressSpaces p).frontier) (stateBase rm) ∧
      z'.addressSpaces .state = packState rm w₁ w₂ yst ∧
      z'.addressSpaces .output = z.addressSpaces .output := by
  have hpk := packAddressSpace_packed (base := stateBase rm) hdr hw₂ hyst
  cases rm with
  | fixed =>
    refine ⟨z, .skip ⟨rfl, fun _ => rfl⟩, ?_, rfl⟩
    exact eq_packAddressSpace_of_packed hw₂ (hzb.2 .state).2
      (congrArg Cslib.WordRAM.AddressSpace.width hzst)
      (congrArg Cslib.WordRAM.AddressSpace.frontier hzst) (hzst ▸ hpk) (fun _ ha => nomatch ha)
  | full =>
    have hlt : z.regs addr < (z.addressSpaces .state).frontier := by
      rw [haddr, hzst]
      dsimp only [packAddressSpace, stateBase]
      omega
    have hv : Fits (z.addressSpaces .state).width (z.regs stReg) := by
      rw [hzst]
      exact hzb.1 stReg
    have he := CodeExecPeak.store (σ := ThreeAddressSpaceSig (.readWrite .full))
      (B := .exact) (w := w₂) (t := .state) (ht := rfl) hlt hv
    have hwb := hzb.write hlt hv
    refine ⟨z.write .state (z.regs addr) (z.regs stReg), he, ?_,
      Data.write_addressSpaces_ne z (t := .state) (i := .output) (fun h => nomatch h) _ _⟩
    refine eq_packAddressSpace_of_packed hw₂ (hwb.2 .state).2
      ((Data.write_width ..).trans (congrArg Cslib.WordRAM.AddressSpace.width hzst))
      ((Data.write_frontier ..).trans (congrArg Cslib.WordRAM.AddressSpace.frontier hzst)) ?_ ?_
    · refine (hzst ▸ hpk).congr hw₂ fun a hlo _ => ?_
      have hne : a ≠ 0 := Nat.ne_of_gt hlo
      rw [Data.write_mem_self, haddr, Function.update_of_ne hne]
    · intro a ha
      have ha0 : a = 0 := Nat.lt_one_iff.mp ha
      rw [Data.write_mem_self, haddr, hst, ha0, Function.update_self]

private structure CallPortsRel (rm : ResizeMode) (readState : Bool) (w₁ w₂ : ℕ)
    (src tgt : AddressSpaceStore ThreeAddressSpacePort) : Prop where
  src_bounded : src.Bounded
  tgt_bounded : tgt.Bounded
  src_width : ∀ p, (src p).width = w₁
  tgt_width : ∀ p, (tgt p).width = w₂
  frontier_eq : ∀ p, (tgt p).frontier =
    callBase rm readState p + packedWords (src p).frontier w₁ w₂
  packed : ∀ p, PackedMem (callBase rm readState p) (src p).frontier w₁ w₂
    (src p).mem (tgt p).mem

private def FixedFrontiers (rm : ResizeMode) (stFr outFr : ℕ)
    (s : AddressSpaceStore ThreeAddressSpacePort) : Prop :=
  (s .output).frontier = outFr ∧ (rm = .fixed → (s .state).frontier = stFr)

private theorem step_frontier_eq_of_fixed {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r w : ℕ} {p : Program σ B r} {s s' : State ι r} {t : ι}
    (hs : step w p s = .next s') (hng : (σ t).canGrow = false) (hns : (σ t).canShrink = false) :
    (s'.data.addressSpaces t).frontier = (s.data.addressSpaces t).frontier := by
  rcases hpc : p[s.pc]? with _ | (o | _ | _ | _ | _) <;> simp only [step, hpc] at hs
  all_goals try contradiction
  · cases hev : o.eval w s.data with
    | none => simp [hev] at hs
    | some y =>
      cases Outcome.next.inj (by simpa [hev] using hs)
      exact le_antisymm (Op.eval_frontier_le_of_not_canGrow hev hng)
        (Op.eval_le_frontier_of_not_canShrink hev hns)
  · cases hs
    rfl
  · cases hs
    rfl

private def withFixedFrontiers {rm : ResizeMode} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ exitPc : ℕ}
    {p₁ : Program (ThreeAddressSpaceSig (.readWrite rm)) B₁ r₁}
    {p₂ : Program (ThreeAddressSpaceSig (.readWrite rm)) B₂ r₂}
    (S : SubprogSim w₁ w₂ p₁ p₂ exitPc) (stFr outFr : ℕ) :
    SubprogSim w₁ w₂ p₁ p₂ exitPc :=
  { S with
    Rel s₁ s₂ := S.Rel s₁ s₂ ∧ FixedFrontiers rm stFr outFr s₁.data.addressSpaces
    frontier_le := fun h => S.frontier_le h.1
    det_step := fun ⟨hr, hf⟩ hs hok =>
      let ⟨s₂', k, hk1, hk2, hdr, hr'⟩ := S.det_step hr hs hok
      ⟨s₂', k, hk1, hk2, hdr, hr', (step_frontier_eq_of_fixed hs rfl rfl).trans hf.1,
        fun hfix => by
          subst hfix
          exact (step_frontier_eq_of_fixed hs rfl rfl).trans (hf.2 rfl)⟩
    rand_step := fun ⟨hr, hf⟩ hpc hfit hok =>
      (S.rand_step hr hpc hfit hok).mono le_rfl le_rfl fun _ _ hr' => ⟨hr', hf⟩
    ExitRel y₁ y₂ := S.ExitRel y₁ y₂ ∧ FixedFrontiers rm stFr outFr y₁.addressSpaces
    exit_step := fun ⟨hr, hf⟩ hs hok =>
      let ⟨y₂, k, hk, hdr, hex⟩ := S.exit_step hr hs hok
      ⟨y₂, k, hk, hdr, hex, hf⟩ }

private def ArmExitRel {r R : ℕ} (rm : ResizeMode) (readState : Bool) (w₁ w₂ : ℕ)
    (L : HeaderLayout R) (y₁ : Data ThreeAddressSpacePort r)
    (y₂ : Data ThreeAddressSpacePort R) : Prop :=
  CallPortsRel rm readState w₁ w₂ y₁.addressSpaces y₂.addressSpaces ∧
    y₂.Bounded w₂ ∧ y₂.regs L.addr = 0 ∧ y₂.regs L.stReg = (y₁.addressSpaces .state).frontier

private abbrev CallExitRel (rm : ResizeMode) (w₁ w₂ initFr outLen : ℕ)
    (fin₁ fin₂ : AddressSpaceStore ThreeAddressSpacePort) : Prop :=
  PackedStateInv rm w₁ w₂ initFr (fin₂ .state) ∧
    unpackState rm w₁ w₂ initFr (fin₂ .state) = fin₁ .state ∧
    unpackAddressSpace 0 w₁ w₂ outLen (fin₂ .output) = fin₁ .output

/-- Simulation obligation for the multi-limb arm `cMulti` of `adjustDSCodeWith`: inside any
program `p` at offset `pc`, starting from an `ASMultiSimRel`-related zero-register source state,
`cMulti` admits a `SubprogSim` with step factor at most `cStep`, retry bound at most `qStep`, zero
exit cost, packed-port peak bounds, and `ASMultiSimRel` exit relation. -/
@[expose] def MultiArmSim {isExact : Bool} {rm : ResizeMode} (readState : Bool)
    {cap r : ℕ} (w₁ w₂ : ℕ)
    (c : Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r)
    (cMulti : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (asMultiRegs r (3 * cap) 3))
    (src : AddressSpaceStore ThreeAddressSpacePort) (cStep : ℕ) (qStep : ℝ≥0∞) : Prop :=
  ∀ (hdrOf : ThreeAddressSpacePort → ℕ → ℕ) {pc : ℕ}
    {p : Program (ThreeAddressSpaceSig (.readWrite rm)) .exact (asMultiRegs r (3 * cap) 3)},
    Contains p pc (cMulti.assemble pc) →
    ∀ {u : Data ThreeAddressSpacePort (asMultiRegs r (3 * cap) 3)},
    ASMultiSimRel r (3 * cap) 3 w₁ w₂ portIdx (callBase rm readState)
      hdrOf (fun _ => 0) (.init src) u →
    ∃ S : SubprogSim w₁ w₂ c.program p (pc + cMulti.size),
      S.c ≤ cStep ∧ S.q ≤ qStep ∧ S.cExit = 0 ∧
      (∀ pk, (∀ t, Fits w₂ (callBase rm readState t + packedWords (pk t) w₁ w₂)) → S.peakOk pk) ∧
      (∀ pk t, S.peakMap pk t ≤ callBase rm readState t + packedWords (pk t) w₁ w₂) ∧
      (∀ y₁ y₂, S.ExitRel y₁ y₂ →
        ASMultiSimRel r (3 * cap) 3 w₁ w₂ portIdx (callBase rm readState)
          hdrOf (fun _ => 0) y₁ y₂) ∧
      S.Rel ⟨0, .init src⟩ ⟨pc, u⟩

private theorem detReach_of_exec_eq {rm : ResizeMode} {R w pc T : ℕ}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact R}
    {p : Program (ThreeAddressSpaceSig (.readWrite rm)) .exact R}
    {x y : Data ThreeAddressSpacePort R} {fr : ThreeAddressSpacePort → ℕ}
    (h : CodeExecPeak w c x (fun z pk => z = y ∧ ∀ t, pk t = fr t) T)
    (hp : Contains p pc (c.assemble pc)) :
    ∃ k ≤ T, DetReach w p fr ⟨pc, x⟩ ⟨pc + c.size, y⟩ k :=
  let ⟨_, _, k, hk, _, ⟨rfl, hpk⟩, hdr⟩ := DetReach.of_codeExecPeak h hp
  ⟨k, hk, hdr.mono_peak fun t => (hpk t).le⟩

private theorem wrapArm_sim {isExact : Bool} {rm : ResizeMode} {readState : Bool}
    {r cap R w₁ w₂ initFr pcArm pcEnd cPre₀ cArm : ℕ} {qArm : ℝ≥0∞}
    (hle : R ≤ adjustRegs r cap) {L : HeaderLayout R}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r}
    {body : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact R}
    {p₂ : Program (ThreeAddressSpaceSig (.readWrite rm)) .exact (adjustRegs r cap)}
    {src tgt : AddressSpaceStore ThreeAddressSpacePort}
    {s₂₀ : State ThreeAddressSpacePort (adjustRegs r cap)}
    {u : Data ThreeAddressSpacePort R} {S_peak pkB : ThreeAddressSpacePort → ℕ}
    (hw₂ : 0 < w₂) (hfix₀ : rm = .fixed → (src .state).frontier = initFr)
    (htgt_le : (fun t => (tgt t).frontier) ≤ pkB)
    (harm : Contains p₂ pcArm ((resetAndRun hle (wrapArm rm readState L body)).assemble pcArm))
    (htail : ∀ z : Data ThreeAddressSpacePort (adjustRegs r cap), ∃ k ≤ 1,
      DetReach w₂ p₂ (fun t => (z.addressSpaces t).frontier)
        ⟨pcArm + (resetAndRun hle (wrapArm rm readState L body)).size, z⟩ ⟨pcEnd, z⟩ k)
    (hhalt : p₂[pcEnd]? = some .halt)
    (hpre : ∃ k ≤ cPre₀ + 3, DetReach w₂ p₂ (fun t => (tgt t).frontier) s₂₀
      ⟨pcArm, ((Data.init tgt).set (dispReg0 r cap) w₁).set (dispReg1 r cap) w₂⟩ k)
    (hload : CodeExecPeak w₂ (loadHeaderCode (rm := rm) readState L) (.init tgt)
      (fun z pk => z = u ∧ ∀ t, pk t = (tgt t).frontier) (if readState then 8 else 7))
    (hbody_sim : ∀ {pc : ℕ} {p : Program (ThreeAddressSpaceSig (.readWrite rm)) .exact R},
      Contains p pc (body.assemble pc) →
      ∃ S : SubprogSim w₁ w₂ c.program p (pc + body.size),
        S.c ≤ cArm ∧ S.q ≤ qArm ∧ S.cExit = 0 ∧ S.peakOk S_peak ∧
        S.peakMap S_peak ≤ pkB ∧
        (∀ y₁ y₂, S.ExitRel y₁ y₂ → ArmExitRel rm readState w₁ w₂ L y₁ y₂) ∧
        S.Rel ⟨0, .init src⟩ ⟨pc, u⟩) :
    ∃ W : WrappedSim w₁ w₂ c.program p₂ (.init src) s₂₀,
      W.sim.c ≤ cArm ∧
      W.cPre + W.sim.cHalt ≤ cPre₀ + ((if readState then 14 else 13) + stateBase rm) + 1 ∧
      W.sim.q ≤ qArm ∧ W.sim.peakOk S_peak ∧ (W.pkPre ⊔ W.sim.peakMap S_peak) ≤ pkB ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        CallExitRel rm w₁ w₂ initFr (src .output).frontier fin₁ fin₂ := by
  let f : Fin R → Fin (adjustRegs r cap) := Fin.castLE hle
  have hf : Function.Injective f := Fin.castLE_injective hle
  let pcBody := pcArm + 2 + (loadHeaderCode (rm := rm) readState L).size
  let epi := storeStateLenCode rm L.addr L.stReg
  have hr2 : Contains p₂ (pcArm + 2) _ := contains_seq_right (contains_seq_right harm)
  have hbe : Contains p₂ pcBody ((Code.seq (body.rename f) (epi.rename f)).assemble pcBody) := by
    simpa only [pcBody, epi, Code.rename, Cslib.Program.Code.map,
      Cslib.Program.Code.size_map] using contains_seq_right hr2
  have hepiC : Contains p₂ (pcBody + body.size) ((epi.rename f).assemble (pcBody + body.size)) := by
    simpa only [Code.size_rename] using contains_seq_right hbe
  let x2 : Data ThreeAddressSpacePort (adjustRegs r cap) :=
    ((Data.init tgt).set (dispReg0 r cap) w₁).set (dispReg1 r cap) w₂
  obtain ⟨kP, hkP, hdrP⟩ := hpre
  obtain ⟨k0, hk0, hdr0⟩ := detReach_of_exec_eq
    (CodeExecPeak.const (x := x2) (fits_zero w₂)) harm.append_left
  obtain ⟨k1, hk1, hdr1⟩ := detReach_of_exec_eq (CodeExecPeak.const (x := x2.set (dispReg0 r cap) 0)
    (fits_zero w₂)) (contains_seq_right harm).append_left
  have hreset : (x2.set (dispReg0 r cap) 0).set (dispReg1 r cap) 0 = Data.init tgt :=
    Data.ext (funext fun j => by
      by_cases h1 : j = dispReg1 r cap <;> by_cases h0 : j = dispReg0 r cap <;>
        simp [x2, Data.set, Data.init, h0, h1]) rfl
  obtain ⟨kL, hkL, hdrL⟩ := detReach_of_exec_eq
    (CodeExecPeak.rename_eq (x := Data.init tgt) hf hload) hr2.append_left
  rw [Code.size_rename] at hdrL
  obtain ⟨hpad, hemb⟩ := embed_replicate_halt_assemble hbe.append_left
  obtain ⟨S, hc, hq, hce, hok, hpm, hexit, hrel⟩ := hbody_sim hpad
  have hpcEpi : pcBody + body.size + (epi.rename f).size =
      pcArm + (resetAndRun hle (wrapArm rm readState L body)).size := by
    simp only [pcBody, epi, resetAndRun, wrapArm, Code.size_rename, Cslib.Program.Code.size]
    omega
  let Sstep := (withFixedFrontiers (S.rename hf hemb fun _ => 0) initFr (src .output).frontier)
    |>.toStepSim (stateBase rm + 2) (CallExitRel rm w₁ w₂ initFr (src .output).frontier)
    fun {y₁ y₃} ⟨⟨he, _⟩, houtFr, hfix⟩ _ hfr => by
      obtain ⟨hpr, hzb, haddr, hst⟩ := hexit y₁ (y₃.comap f) he
      obtain ⟨z', hepi, hz'st, hz'out⟩ := storeStateLenCode_exec rm hw₂ hzb haddr hst
        (live_fits (hpr.src_bounded .state) (hpr.src_width .state))
        (eq_packAddressSpace_of_packed hw₂ (hpr.tgt_bounded .state).2 (hpr.tgt_width .state)
          (hpr.frontier_eq .state) (hpr.packed .state) fun _ _ => rfl)
      obtain ⟨kE, hkE, hdrE⟩ := detReach_of_exec_eq (CodeExecPeak.rename_eq (x := y₃) hf hepi) hepiC
      obtain ⟨kT, hkT, hdrT⟩ := htail (z'.extend f y₃)
      have hE := (hpcEpi ▸ hdrE).mono_peak hfr
      obtain ⟨_, _, hend, hsub, hgo⟩ := (hE.trans (hdrT.mono_peak hE.frontier_le_end)).haltsPeak
      have hdec := hz'st ▸ unpackState_packState hw₂ (hpr.src_bounded .state)
        (hpr.src_width .state) hfix
      have hlast : HaltsPeak w₂ p₂ _ (fun f q => f = z'.addressSpaces ∧ q ≤ _) 1 :=
        .halt hhalt ⟨rfl, hend.trans hsub⟩
      exact ⟨z'.addressSpaces,
        (hgo hlast).mono (fun _ _ ⟨_, h, heq⟩ => ⟨h.1, heq ▸ sup_le hsub h.2⟩) (by omega),
        ⟨hdec.symm ▸ (hst ▸ hzb.1 L.stReg), hdec.symm ▸ hz'st⟩, hdec,
        houtFr ▸ unpackAddressSpace_of_packed (hpr.src_bounded .output).2 (hpr.src_width .output)
          (hz'out.symm ▸ hpr.packed .output)⟩
  refine ⟨⟨Sstep, cPre₀ + (if readState then 13 else 12), fun t => (tgt t).frontier,
      ⟨pcBody, u.extend f (.init tgt)⟩, kP + (k0 + (k1 + kL)),
      by cases readState <;> simp only [Bool.false_eq_true, ↓reduceIte] at hkL ⊢ <;> omega,
      hdrP.trans (hdr0.trans ((hreset ▸ hdr1).trans hdrL)),
      ⟨⟨by simpa only [Data.comap_extend hf, State.init] using hrel,
        fun j hj => Data.extend_regs_of_notMem _ _ hj⟩, rfl, hfix₀⟩⟩,
    hc, ?_, hq, hok, sup_le htgt_le hpm, fun _ _ => id⟩
  change cPre₀ + (if readState then 13 else 12) + (S.cExit + (stateBase rm + 2)) ≤ _
  cases readState <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem singleArm_rel {rm : ResizeMode} {readState : Bool} {r w₁ w₂ : ℕ}
    {src tgt : AddressSpaceStore ThreeAddressSpacePort}
    {u : Data ThreeAddressSpacePort (asSingleRegs r 3)}
    (hp : CallPortsRel rm readState w₁ w₂ src tgt)
    (hu : HeaderLoaded (singleLayout r) w₁ w₂ tgt
      (src .state).frontier (src .input).frontier (src .output).frontier u) :
    ASSingleSimRel r 3 w₁ w₂ portIdx (callBase rm readState)
      (fun t => (tgt t).mem) (fun _ => 0) (.init src) u := by
  obtain ⟨hub, rfl, hw, hst, hin, hout, hz⟩ := hu
  have hz' (j : Fin (asSingleRegs r 3))
      (h : j.val ≠ r + 1 ∧ ¬(r + 12 ≤ j.val ∧ j.val < r + 15)) : u.regs j = 0 := by
    apply hz <;> fin_index [singleLayout, asSingleWidthReg, singleWidthReg, singleRegs]
  refine ⟨⟨Data.bounded_init w₁ hp.src_bounded, hub, hp.src_width, hp.tgt_width, hw,
      fun i => hz' _ ⟨Nat.ne_of_lt (i.isLt.trans (Nat.lt_succ_self _)),
        fun h => Nat.not_lt.mpr h.1 (Nat.lt_add_right 12 i.isLt)⟩, hp.frontier_eq,
      fun p => match p with | .state => hst | .input => hin | .output => hout, hp.packed⟩,
    ⟨hz' _ ⟨Nat.ne_of_lt (Nat.lt_succ_self r),
        fun h => Nat.not_lt.mpr h.1 (Nat.lt_add_of_pos_right (by decide))⟩, fun m => hz' _ ?_⟩,
    fun q hq => (hq (portIdx_mem_range q)).elim, fun _ _ _ => rfl⟩
  unfold asSingleResizeMap
  split_ifs <;> simp only [asSingleEmbed, Fin.val_castAdd, singleScratch, singleRegs] <;> omega

private theorem multiArm_rel {rm : ResizeMode} {readState : Bool} {r d w₁ w₂ : ℕ}
    {src tgt : AddressSpaceStore ThreeAddressSpacePort}
    {u : Data ThreeAddressSpacePort (asMultiRegs r d 3)}
    (hp : CallPortsRel rm readState w₁ w₂ src tgt)
    (hu : HeaderLoaded (multiLayout r d) w₁ w₂ tgt
      (src .state).frontier (src .input).frontier (src .output).frontier u) :
    ASMultiSimRel r d 3 w₁ w₂ portIdx (callBase rm readState)
      (fun t => (tgt t).mem) (fun _ => 0) (.init src) u := by
  obtain ⟨hub, rfl, hw, hst, hin, hout, hz⟩ := hu
  have hz' (j : Fin (multiRegs r d)) (h : j.val ≠ r * d + 1) :
      u.regs (asMultiEmbed r d 3 j) = 0 := by
    have := j.isLt
    apply hz <;> fin_index [multiLayout, asMultiWidthReg, multiWidthReg]
  have hlimb (i : Fin r) (l : Fin d) : u.regs (asMultiLimb r d 3 i l) = 0 :=
    hz' _ (Nat.ne_of_lt ((multiLimb_lt r d i l).trans (Nat.lt_succ_self _)))
  exact ⟨⟨Data.bounded_init w₁ hp.src_bounded, hub, hp.src_width, hp.tgt_width, hw,
      fun i l => hlimb i l ▸ Nat.two_pow_pos _,
      fun i => by simp only [hlimb, List.ofFn_const, Nat.ofDigits_replicate_zero, Data.init],
      hp.frontier_eq, fun p => match p with | .state => hst | .input => hin | .output => hout,
      hp.packed⟩, ⟨hz' _ (by simp), hz' _ (by simp), hz' _ (by simp),
    fun m => hz' _ (show r * d + 4 + m.val ≠ r * d + 1 by omega)⟩,
    fun q hq => (hq (portIdx_mem_range q)).elim, fun _ _ _ => rfl⟩

private theorem wrapFromInit_sim {isExact : Bool} {rm : ResizeMode} {readState : Bool}
    {cap r w₁ w₂ initFr pc₀ cPre₀ cMultiStep : ℕ} {qMulti : ℝ≥0∞}
    {S_peak : ThreeAddressSpacePort → ℕ}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r}
    {cMulti : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (asMultiRegs r (3 * cap) 3)}
    {p₂ : Program (ThreeAddressSpaceSig (.readWrite rm)) .exact (adjustRegs r cap)}
    {src tgt : AddressSpaceStore ThreeAddressSpacePort}
    {s₂₀ : State ThreeAddressSpacePort (adjustRegs r cap)}
    (hw₂ : 2 ≤ w₂) (hread : readState = false → rm = .full)
    (hp : CallPortsRel rm readState w₁ w₂ src tgt)
    (hh0 : (tgt .input).mem 0 = w₁)
    (hh1 : (tgt .input).mem 1 = (src .input).frontier)
    (hh2 : (tgt .input).mem 2 = (src .output).frontier)
    (hhst : (if readState then (tgt .input).mem 3 else (tgt .state).mem 0) =
      (src .state).frontier)
    (hfix₀ : rm = .fixed → (src .state).frontier = initFr)
    (hsrc_le : ∀ t, (src t).frontier ≤ S_peak t)
    (hfitEnd : ∀ t, Fits w₂ (callBase rm readState t + packedWords (S_peak t) w₁ w₂))
    (hp₂ : Contains p₂ pc₀
      ((wrapFromInit rm readState
        (compileSingle isExact portIdx (callBase rm readState) c) cMulti).assemble pc₀))
    (hhalt : p₂[pc₀ + (wrapFromInit rm readState
      (compileSingle isExact portIdx (callBase rm readState) c) cMulti).size]? = some .halt)
    (hpre : ∃ k ≤ cPre₀, DetReach w₂ p₂ (fun t => (tgt t).frontier) s₂₀ ⟨pc₀, .init tgt⟩ k)
    (hMulti : w₂ < w₁ → MultiArmSim readState w₁ w₂ c cMulti src cMultiStep qMulti) :
    ∃ W : WrappedSim w₁ w₂ c.program p₂ (.init src) s₂₀,
      W.sim.c ≤ (if w₁ ≤ w₂ then asSingleStepFactor else cMultiStep) ∧
      W.cPre + W.sim.cHalt ≤ cPre₀ + ((if readState then 14 else 13) + stateBase rm) + 1 ∧
      W.sim.q ≤ qMulti ∧ W.sim.peakOk S_peak ∧
      (W.pkPre ⊔ W.sim.peakMap S_peak) ≤
        (fun t => callBase rm readState t + packedWords (S_peak t) w₁ w₂) ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        CallExitRel rm w₁ w₂ initFr (src .output).frontier fin₁ fin₂ := by
  have hw₂_pos : 0 < w₂ := by omega
  have hinFr := hp.frontier_eq .input ▸ Nat.le_add_right (inputBase readState) _
  have htgt_le (t : ThreeAddressSpacePort) :=
    (hp.frontier_eq t).le.trans (Nat.add_le_add_left (packedWords_mono (hsrc_le t) le_rfl) _)
  have mkLoad {R : ℕ} (L : HeaderLayout R) := by
    simpa only [hh0, hh1, hh2, hhst] using loadHeaderCode_exec (rm := rm) readState L hw₂
      hp.tgt_bounded hp.tgt_width hinFr fun hr =>
        (hp.frontier_eq .state).symm ▸ (hread hr).symm ▸ Nat.add_pos_left Nat.zero_lt_one _
  let x1 : Data ThreeAddressSpacePort (adjustRegs r cap) := (Data.init tgt).set (dispReg0 r cap) w₁
  let x2 := x1.set (dispReg1 r cap) w₂
  let pos := resetAndRun (le_max_right _ _) (wrapArm rm readState (multiLayout r (3 * cap)) cMulti)
  let neg := resetAndRun (cap := cap) (le_max_left _ _) (wrapArm rm readState (singleLayout r)
    (compileSingle isExact portIdx (callBase rm readState) c))
  have hbr : Contains p₂ (pc₀ + 2)
      ((Code.branch (.lt (dispReg1 r cap) (dispReg0 r cap)) pos neg).assemble (pc₀ + 2)) :=
    contains_seq_right (contains_seq_right hp₂)
  obtain ⟨kP, hkP, hdrP⟩ := hpre
  obtain ⟨k0, hk0, hdr0⟩ := detReach_of_exec_eq (CodeExecPeak.load (x := Data.init tgt)
    ((by decide : 0 < 3).trans_le ((three_le_inputBase readState).trans hinFr))
    (hp.tgt_width .input ▸ (hp.tgt_bounded .input).mem_fits 0)) hp₂.append_left
  simp only [Data.init, hh0] at hdr0
  obtain ⟨k1, hk1, hdr1⟩ := detReach_of_exec_eq (x := x1) (y := x2)
    (CodeExecPeak.op (o := .addressSpaceWidth (dispReg1 r cap) .input) (Data.put_eq_some.mpr
      ⟨by simpa [x1, Data.set, Data.init, hp.tgt_width .input] using fits_self w₂,
        by simp [x2, x1, Data.set, Data.init, hp.tgt_width .input]⟩) ⟨rfl, fun _ => max_self _⟩)
    (contains_seq_right hp₂).append_left
  have hcond :
      (Cond.lt (dispReg1 r cap) (dispReg0 r cap)).Holds ⟨x2.regs, fun _ => 0⟩ ↔ w₂ < w₁ := by
    simp [Cond.Holds, x2, x1, Data.set, Fin.ext_iff]
  have hhalt' : p₂[pc₀ + 2 + neg.size + pos.size + 2]? = some .halt := by
    convert hhalt using 2
    simp only [wrapFromInit, pos, neg, Cslib.Program.Code.size]
    omega
  have hdisp {dst : ℕ} (hs : step w₂ p₂ ⟨pc₀ + 2, x2⟩ = .next ⟨dst, x2⟩) :
      ∃ k ≤ cPre₀ + 3, DetReach w₂ p₂ (fun t => (tgt t).frontier) s₂₀ ⟨dst, x2⟩ k :=
    ⟨_, by omega, (hdrP.trans (hdr0.trans hdr1)).trans (.step le_rfl hs (.refl le_rfl))⟩
  by_cases hlt : w₂ < w₁
  · simp only [Nat.not_le.mpr hlt, ↓reduceIte]
    obtain ⟨u, hload, hu⟩ := mkLoad (multiLayout r (3 * cap))
    exact wrapArm_sim (le_max_right _ _) hw₂_pos hfix₀ htgt_le (contains_branch_pos hbr)
      (fun _ => ⟨0, Nat.zero_le 1, Nat.add_right_comm _ 2 pos.size ▸ .refl le_rfl⟩) hhalt'
      (hdisp (by simp [step, hbr.head, hcond.mpr hlt])) hload fun hpad =>
        let ⟨S, hSc, hSq, hSe, hSok, hSpm, hSex, hSr⟩ := hMulti hlt _ hpad (multiArm_rel hp hu)
        ⟨S, hSc, hSq, hSe, hSok S_peak hfitEnd, hSpm S_peak, fun y₁ y₂ he =>
          let ⟨hr, hs, _, _⟩ := hSex y₁ y₂ he
          ⟨⟨hr.src_bounded.2, hr.tgt_bounded.2, hr.src_width, hr.tgt_width, hr.frontier_eq,
            hr.packed⟩, hr.tgt_bounded, hs.2.2.1, hr.size_eq .state⟩, hSr⟩
  · simp only [Nat.not_lt.mp hlt, ↓reduceIte]
    obtain ⟨u, hload, hu⟩ := mkLoad (singleLayout r)
    exact wrapArm_sim (le_max_left _ _) hw₂_pos hfix₀ htgt_le hbr.cons_tail.append_left
      (fun _ => ⟨1, le_rfl, .step le_rfl (by rw [step, contains_branch_jump hbr]) (.refl le_rfl)⟩)
      hhalt' (hdisp (by simp [step, hbr.head, mt hcond.mp hlt])) hload fun hpad =>
        ⟨compileSingleSubprogSim portIdx_injective _ (fun t => (tgt t).mem) (fun _ => 0) hw₂_pos
            (Nat.not_lt.mp hlt) hpad, le_rfl, zero_le, rfl, hfitEnd, fun _ => le_rfl,
          fun _ _ ⟨hr, hs, _, _⟩ => ⟨⟨hr.src_bounded.2, hr.tgt_bounded.2, hr.src_width,
            hr.tgt_width, hr.frontier_eq, hr.packed⟩, hr.tgt_bounded, hs.1, hr.size_eq .state⟩,
          compileSingleSubprogSim_rel_entry portIdx_injective _ _ _ hw₂_pos (Nat.not_lt.mp hlt)
            (singleArm_rel hp hu)⟩

private theorem packedCall_pre {rm : ResizeMode} {readState : Bool}
    {w₁ w₂ outLen stHdr stPeak : ℕ} {st st' inp : Cslib.WordRAM.AddressSpace}
    (hw₂_pos : 0 < w₂) (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hstb : st.Bounded) (hstw : st.width = w₁) (hinb : inp.Bounded) (hinw : inp.width = w₁)
    (hst'b : st'.Bounded) (hst'w : st'.width = w₂)
    (hst'f : st'.frontier = stateBase rm + packedWords st.frontier w₁ w₂)
    (hst'p : PackedMem (stateBase rm) st.frontier w₁ w₂ st.mem st'.mem)
    (hstLen : if readState then stHdr = st.frontier else st'.mem 0 = st.frontier)
    (hst_fit : Fits w₂ st.frontier)
    (hin_fit : PackedPortFits (inputBase readState) w₁ w₂ inp.frontier)
    (hout_fit : PackedPortFits 0 w₁ w₂ outLen)
    (hpk_fit : Fits w₂ (stateBase rm + packedWords stPeak w₁ w₂)) :
    let inp' := packInput readState w₁ w₂ outLen stHdr inp
    CallPortsRel rm readState w₁ w₂ (callStore st inp w₁ outLen)
        (callStore st' inp' w₂ (packedWords outLen w₁ w₂)) ∧
      inp'.mem 0 = w₁ ∧ inp'.mem 1 = inp.frontier ∧ inp'.mem 2 = outLen ∧
      (if readState then inp'.mem 3 else st'.mem 0) = st.frontier ∧
      ∀ p, Fits w₂ (callBase rm readState p +
        packedWords (threeAddressSpacePeak stPeak inp.frontier outLen p) w₁ w₂) := by
  intro inp'
  have hw₁f : Fits w₂ w₁ := (lt_or_ge w₂ w₁).elim hw₁_fit fun _ => by fits [fits_self w₂]
  have hin_mem {a : ℕ} (ha : a < inputBase readState) :
      inp'.mem a = min (if a = 0 then w₁ else if a = 1 then inp.frontier
        else if a = 2 then outLen else stHdr) (2 ^ w₂ - 1) :=
    packAddressSpace_mem_lt _ hw₂_pos ha
  have hib3 : 3 ≤ inputBase readState := three_le_inputBase readState
  refine ⟨⟨bounded_callStore hstb hinb,
      bounded_callStore hst'b (packInput_bounded hw₂_pos),
      fun p => match p with | .state => hstw | .input => hinw | .output => rfl,
      fun p => match p with | .state => hst'w | .input => rfl | .output => rfl,
      fun p => match p with | .state => hst'f | .input => rfl | .output => (Nat.zero_add _).symm,
      fun p => match p with
        | .state => hst'p
        | .input => packAddressSpace_packed _ hw₂_pos (live_fits hinb hinw)
        | .output => packedMem_zero hw₂_pos fun _ _ _ => rfl⟩,
    by simpa [min_mask_eq hw₁f] using hin_mem (by omega : 0 < inputBase readState),
    by simpa [min_mask_eq (fits_len_of_packedPortFits hw₂_pos hin_fit)] using
      hin_mem (by omega : 1 < inputBase readState),
    by simpa [min_mask_eq (fits_len_of_packedPortFits hw₂_pos hout_fit)] using
      hin_mem (by omega : 2 < inputBase readState), ?_,
    fun p => match p with | .state => hpk_fit | .input => hin_fit.1 | .output => hout_fit.1⟩
  cases readState with
  | true =>
    simp only [↓reduceIte] at hstLen ⊢
    simpa [hstLen, min_mask_eq hst_fit] using hin_mem (by decide : 3 < inputBase true)
  | false => exact hstLen

private theorem packed_peak_le {rm : ResizeMode} {readState : Bool}
    {w₁ w₂ stPeak inLen outLen : ℕ} {pk : ThreeAddressSpacePort → ℕ}
    (hpk : ∀ p, pk p ≤ callBase rm readState p +
      packedWords (threeAddressSpacePeak stPeak inLen outLen p) w₁ w₂)
    (p : ThreeAddressSpacePort) :
    pk p ≤ threeAddressSpacePeak (stateBase rm + packedWords stPeak w₁ w₂)
      (inputBase readState + packedWords inLen w₁ w₂) (packedWords outLen w₁ w₂) p := by
  cases p with
  | state => exact hpk .state
  | input => exact hpk .input
  | output => simpa [callBase, threeAddressSpacePeak] using hpk .output

/-! ## `DSSim` certificate and deterministic `StateTransitionImpl` reduction -/

private theorem compileMulti_armSim {isExact : Bool} {rm : ResizeMode} {readState : Bool}
    {C r w₁ w₂ : ℕ}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r}
    {src : AddressSpaceStore ThreeAddressSpacePort}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hhalts : ∃ T : ℕ, Halts w₁ c.program ⟨0, .init src⟩ (fun _ => True) T) :
    MultiArmSim readState w₁ w₂ c (compileMulti isExact C portIdx (callBase rm readState) c)
      src (asMultiStepFactor C (asMaxConstBits c)) 0 :=
  fun hdrOf {_ _} hp {_} hu =>
    ⟨compileMultiSubprogSim portIdx_injective (callBase rm readState) hdrOf (fun _ => 0)
        hw₂ hC hp,
      le_rfl, le_rfl, rfl, fun _ => id, fun _ _ => le_rfl, fun _ _ => id,
      CodeMacro.Sound.blockRel_entry _ hu, hhalts⟩

private theorem adjust_init_sim {isExact : Bool} {rm : ResizeMode}
    {cap r w₁ w₂ outW₁ initFr₁ initPk₁ initOutLen₁ cMultiStep : ℕ} {qMulti : ℝ≥0∞}
    {initIn₁ : Cslib.WordRAM.AddressSpace}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r}
    {cMulti : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (asMultiRegs r (3 * cap) 3)}
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : initIn₁.width = w₁) (hout_width : outW₁ = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ initIn₁.frontier)
    (hinitOut_fit : PackedPortFits 0 w₁ w₂ initOutLen₁)
    (hinitIn_b : initIn₁.Bounded) (hfr_le : initFr₁ ≤ initPk₁)
    (hfit₂ : Fits w₂ (stateBase rm + packedWords initPk₁ w₁ w₂)) (hfit₁ : Fits w₁ initPk₁)
    (hMulti : w₂ < w₁ → MultiArmSim true w₁ w₂ c cMulti
      (callStore (zeroAddressSpace w₁ initFr₁) initIn₁ w₁ initOutLen₁) cMultiStep qMulti) :
    let inp' := packInput true w₁ w₂ initOutLen₁ initFr₁ initIn₁
    let p₂ := (Code.seq (initStateHeaderCode rm (dispReg1 r cap).isLt)
      (wrapFromInit rm true (compileSingle isExact portIdx (callBase rm true) c) cMulti)).program
    ∃ W : WrappedSim w₁ w₂ c.program p₂
        (.init (callStore (zeroAddressSpace w₁ initFr₁) initIn₁ outW₁ initOutLen₁))
        (.init (callStore (zeroAddressSpace w₂ (packedWords initFr₁ w₁ w₂))
          inp' w₂ (packedWords initOutLen₁ w₁ w₂))),
      W.sim.c ≤ (if w₁ ≤ w₂ then asSingleStepFactor else cMultiStep) ∧
      W.cPre + W.sim.cHalt ≤ adjustCallOverhead rm true + 1 ∧
      W.sim.q ≤ qMulti ∧
      W.sim.peakOk (threeAddressSpacePeak initPk₁ initIn₁.frontier initOutLen₁) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak initPk₁ initIn₁.frontier initOutLen₁)) ≤
        threeAddressSpacePeak (stateBase rm + packedWords initPk₁ w₁ w₂)
          inp'.frontier (packedWords initOutLen₁ w₁ w₂) ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        CallExitRel rm w₁ w₂ initFr₁ initOutLen₁ fin₁ fin₂ := by
  subst outW₁
  intro inp' p₂
  have hw₂ : 3 ≤ w₂ := two_lt_of_initIn_fit hinitIn_fit
  have hpk_tgt : Fits w₂ initPk₁ := (fits_src_and_tgt (by omega) hfit₂ fun _ => hfit₁).2
  have hpw_le : packedWords initFr₁ w₁ w₂ ≤ packedWords initPk₁ w₁ w₂ :=
    packedWords_mono hfr_le le_rfl
  obtain ⟨hports, hh0, hh1, hh2, hhst, hfitEnd⟩ := packedCall_pre (readState := true)
    (by omega) hw₁_fit (bounded_zeroAddressSpace w₁ initFr₁) rfl hinitIn_b hinitIn_width
    (bounded_zeroAddressSpace w₂ _) rfl rfl (packedMem_zero (by omega) fun _ _ _ => rfl)
    rfl (show Fits w₂ initFr₁ by fits) hinitIn_fit hinitOut_fit hfit₂
  have hfull : Contains p₂ 0 ((Code.seq (initStateHeaderCode rm (dispReg1 r cap).isLt)
      (wrapFromInit rm true (compileSingle isExact portIdx (callBase rm true) c) cMulti)).assemble
      0) := ⟨[], [.halt], rfl, rfl⟩
  have hpreE := initStateHeaderCode_exec (B := .exact) (w := w₂) (m := packedWords initFr₁ w₁ w₂)
    rm (dispReg1 r cap).isLt inp' (packedWords initOutLen₁ w₁ w₂) (by fits)
  obtain ⟨_, _, k0, hk0, _, ⟨rfl, hp0⟩, hdr0⟩ := DetReach.of_codeExecPeak hpreE hfull.append_left
  obtain ⟨W, hc, hov, hq, hok, hpk, hex⟩ := wrapFromInit_sim (readState := true)
    (pc₀ := (initStateHeaderCode (B := .exact) rm (dispReg1 r cap).isLt).size)
    (cPre₀ := 2 * stateBase rm) (by omega) (fun h => nomatch h) hports hh0 hh1 hh2 hhst
    (fun _ => rfl) (fun t => match t with | .state => hfr_le | .input | .output => le_rfl) hfitEnd
    (by simpa only [Nat.zero_add] using contains_seq_right hfull)
    (by simp [p₂, Code.program])
    ⟨k0, hk0, by
      rw [Nat.zero_add] at hdr0
      exact hdr0.mono_peak hp0⟩ hMulti
  refine ⟨W, hc, hov.trans ?_, hq, hok, packed_peak_le hpk, hex⟩
  simp only [adjustCallOverhead, ↓reduceIte]
  omega

private theorem adjust_op_sim {isExact : Bool} {rm : ResizeMode}
    {cap r w₁ w₂ outW₁ initFr₁ outL₁ pk₁ cMultiStep : ℕ} {qMulti : ℝ≥0∞}
    {st₂ inp₁ : Cslib.WordRAM.AddressSpace}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r}
    {cMulti : Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (asMultiRegs r (3 * cap) 3)}
    (hw₂ : 2 ≤ w₂) (hw₁_fit : w₂ < w₁ → Fits w₂ w₁) (hout_width : outW₁ = w₁)
    (hinv : PackedStateInv rm w₁ w₂ initFr₁ st₂)
    (hstb : (unpackState rm w₁ w₂ initFr₁ st₂).Bounded)
    (hstw : (unpackState rm w₁ w₂ initFr₁ st₂).width = w₁)
    (hfr_le : (unpackState rm w₁ w₂ initFr₁ st₂).frontier ≤ pk₁)
    (hinb : inp₁.Bounded) (hinw : inp₁.width = w₁)
    (hin_fit : PackedPortFits (inputBase (opReadState rm)) w₁ w₂ inp₁.frontier)
    (hout_fit : PackedPortFits 0 w₁ w₂ outL₁)
    (hfit₂ : Fits w₂ (stateBase rm + packedWords pk₁ w₁ w₂))
    (hMulti : w₂ < w₁ → MultiArmSim (opReadState rm) w₁ w₂ c cMulti
      (callStore (unpackState rm w₁ w₂ initFr₁ st₂) inp₁ w₁ outL₁) cMultiStep qMulti) :
    let inp' := packInput (opReadState rm) w₁ w₂ outL₁ initFr₁ inp₁
    let p₂ := (wrapFromInit rm (opReadState rm)
      (compileSingle isExact portIdx (callBase rm (opReadState rm)) c) cMulti).program
    ∃ W : WrappedSim w₁ w₂ c.program p₂
        (.init (callStore (unpackState rm w₁ w₂ initFr₁ st₂) inp₁ outW₁ outL₁))
        (.init (callStore st₂ inp' w₂ (packedWords outL₁ w₁ w₂))),
      W.sim.c ≤ (if w₁ ≤ w₂ then asSingleStepFactor else cMultiStep) ∧
      W.cPre + W.sim.cHalt ≤ adjustCallOverhead rm (opReadState rm) + 1 ∧
      W.sim.q ≤ qMulti ∧
      W.sim.peakOk (threeAddressSpacePeak pk₁ inp₁.frontier outL₁) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak pk₁ inp₁.frontier outL₁)) ≤
        threeAddressSpacePeak (stateBase rm + packedWords pk₁ w₁ w₂)
          inp'.frontier (packedWords outL₁ w₁ w₂) ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        CallExitRel rm w₁ w₂ initFr₁ outL₁ fin₁ fin₂ := by
  subst outW₁
  intro inp' p₂
  have hw₂_pos : 0 < w₂ := by omega
  have hst_pack : PackedMem (stateBase rm) (unpackState rm w₁ w₂ initFr₁ st₂).frontier w₁ w₂
      (unpackState rm w₁ w₂ initFr₁ st₂).mem st₂.mem :=
    (congrArg Cslib.WordRAM.AddressSpace.mem hinv.2).symm ▸
      packAddressSpace_packed _ hw₂_pos (live_fits hstb hstw)
  obtain ⟨hports, hh0, hh1, hh2, hhst, hfitEnd⟩ := packedCall_pre (readState := opReadState rm)
    hw₂_pos hw₁_fit hstb hstw hinb hinw (hinv.bounded hw₂_pos)
    (congrArg Cslib.WordRAM.AddressSpace.width hinv.2)
    (congrArg Cslib.WordRAM.AddressSpace.frontier hinv.2) hst_pack
    (by cases rm <;> rfl) hinv.1 hin_fit hout_fit hfit₂
  obtain ⟨W, hc, hov, hq, hok, hpk, hex⟩ := wrapFromInit_sim (readState := opReadState rm)
    (pc₀ := 0) (cPre₀ := 0) hw₂ (fun h => by cases rm <;> first | rfl | cases h)
    hports hh0 hh1 hh2 hhst (fun h => by
      subst h
      rfl)
    (fun t => match t with | .state => hfr_le | .input | .output => le_rfl) hfitEnd
    ⟨[], [.halt], rfl, rfl⟩ (by simp) ⟨0, le_rfl, .refl le_rfl⟩ hMulti
  refine ⟨W, hc, hov.trans ?_, hq, hok, packed_peak_le hpk, hex⟩
  cases rm <;> simp only [adjustCallOverhead, opReadState, stateBase, Bool.false_eq_true,
    ↓reduceIte] <;> omega

/-- Computable parameterized `DSSim` certificate backing `adjustDSCodeWith`, shared by
deterministic (`adjustDSSim`) and sibling (such as randomized) word-size wrappers.

Uses `stateInv := PackedStateInv rm w₁ w₂ initFr₁`, `decodeState := unpackState rm w₁ w₂ initFr₁`,
`spaceMap := fun s => stateBase rm + packedWords s w₁ w₂`, `initFr₂ := packedWords initFr₁ w₁ w₂`,
`initPk₂ := stateBase rm + packedWords initPk₁ w₁ w₂`, additive overheads
`ovInit := adjustCallOverhead rm true` and `ovOp := adjustCallOverhead rm (opReadState rm)`,
per-step bounds `asSingleStepFactor` (when `w₁ ≤ w₂`) or `cMultiInit`/`cMultiOp` (when `w₂ < w₁`),
and retry-probability bounds `qInit`/`qOp`. Passing `opExtra = none` leaves `opCallOk` as the three
width/port-fit conjuncts with no trailing `True`; passing `some Q` conjoins `Q` as a fourth
conjunct. Both `hinitIn_width` and `hinitOut_fit` are guarded by all four `DSSim.init_sim`
hypotheses. -/
@[expose] def adjustDSSimWith {isExact : Bool} {rm : ResizeMode} {cap r w₁ w₂ : ℕ}
    (compileMultiArm : (readState : Bool) →
      Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r →
      Code (ThreeAddressSpaceSig (.readWrite rm)) .exact (asMultiRegs r (3 * cap) 3))
    (P : DSCode rm (wordBasis isExact) r)
    (outW₁ initFr₁ initPk₁ initOutLen₁ : ℕ) (initIn₁ : Cslib.WordRAM.AddressSpace)
    (cMultiInit cMultiOp : ℕ) (qInit qOp : ℝ≥0∞)
    (hqInit_lt : qInit < 1) (hqOp_lt : qOp < 1)
    (opExtra : Option (Cslib.WordRAM.AddressSpace → Cslib.WordRAM.AddressSpace → ℕ → ℕ → Prop))
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : initIn₁.Bounded → initFr₁ ≤ initPk₁ →
      Fits w₂ (stateBase rm + packedWords initPk₁ w₁ w₂) → Fits w₁ initPk₁ →
      initIn₁.width = w₁)
    (hout_width : outW₁ = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ initIn₁.frontier)
    (hinitOut_fit : initIn₁.Bounded → initFr₁ ≤ initPk₁ →
      Fits w₂ (stateBase rm + packedWords initPk₁ w₁ w₂) → Fits w₁ initPk₁ →
      PackedPortFits 0 w₁ w₂ initOutLen₁)
    (hMultiInit : w₂ < w₁ → initIn₁.Bounded → initFr₁ ≤ initPk₁ →
      Fits w₂ (stateBase rm + packedWords initPk₁ w₁ w₂) → Fits w₁ initPk₁ →
      MultiArmSim true w₁ w₂ P.initCode (compileMultiArm true P.initCode)
        (callStore (zeroAddressSpace w₁ initFr₁) initIn₁ w₁ initOutLen₁) cMultiInit qInit)
    (hMultiOp : ∀ {st₂ inp₁ : Cslib.WordRAM.AddressSpace} {outL₁ pk₁ : ℕ},
      w₂ < w₁ → PackedStateInv rm w₁ w₂ initFr₁ st₂ →
      (unpackState rm w₁ w₂ initFr₁ st₂).frontier ≤ pk₁ → inp₁.Bounded → inp₁.width = w₁ →
      PackedPortFits (inputBase (opReadState rm)) w₁ w₂ inp₁.frontier →
      PackedPortFits 0 w₁ w₂ outL₁ →
      opExtra.elim True (fun Q => Q (unpackState rm w₁ w₂ initFr₁ st₂) inp₁ outL₁ pk₁) →
      Fits w₂ (stateBase rm + packedWords pk₁ w₁ w₂) → Fits w₁ pk₁ →
      MultiArmSim (opReadState rm) w₁ w₂ P.opCode (compileMultiArm (opReadState rm) P.opCode)
        (callStore (unpackState rm w₁ w₂ initFr₁ st₂) inp₁ w₁ outL₁) cMultiOp qOp) :
    DSSim w₁ w₂ w₁ w₂ outW₁ w₂ P (adjustDSCodeWith isExact cap compileMultiArm P)
      initFr₁ initPk₁ initOutLen₁ initIn₁ where
  spaceMap s := stateBase rm + packedWords s w₁ w₂
  spaceMap_mono _ _ h := Nat.add_le_add_left (packedWords_mono h le_rfl) _
  initFr₂ := packedWords initFr₁ w₁ w₂
  initPk₂ := stateBase rm + packedWords initPk₁ w₁ w₂
  initIn₂ := packInput true w₁ w₂ initOutLen₁ initFr₁ initIn₁
  initIn₂_bounded _ := by
    exact packInput_bounded (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
  mapOpIn inp L := packInput (opReadState rm) w₁ w₂ L initFr₁ inp
  mapOpIn_bounded _ := by
    exact packInput_bounded (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
  outLenMap L := packedWords L w₁ w₂
  decodeOut L := unpackAddressSpace 0 w₁ w₂ L
  stateInv := PackedStateInv rm w₁ w₂ initFr₁
  decodeState := unpackState rm w₁ w₂ initFr₁
  state_bounded h _ _ := by
    exact ⟨h.bounded (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit)),
      congrArg Cslib.WordRAM.AddressSpace.width h.2⟩
  state_frontier_le h := (congrArg Cslib.WordRAM.AddressSpace.frontier h.2).le
  cInit := if w₁ ≤ w₂ then asSingleStepFactor else cMultiInit
  ovInit := adjustCallOverhead rm true
  qInit := qInit
  qInit_lt_one := hqInit_lt
  cOp := if w₁ ≤ w₂ then asSingleStepFactor else cMultiOp
  ovOp := adjustCallOverhead rm (opReadState rm)
  qOp := qOp
  qOp_lt_one := hqOp_lt
  opCallOk st₁ inp₁ outL₁ pk₁ :=
    inp₁.width = w₁ ∧
      PackedPortFits (inputBase (opReadState rm)) w₁ w₂ inp₁.frontier ∧
      opExtra.elim (PackedPortFits 0 w₁ w₂ outL₁)
        (fun Q => PackedPortFits 0 w₁ w₂ outL₁ ∧ Q st₁ inp₁ outL₁ pk₁)
  init_sim hinb hfr hfit₂ hfit₁ := by
    exact adjust_init_sim hw₁_fit (hinitIn_width hinb hfr hfit₂ hfit₁) hout_width hinitIn_fit
      (hinitOut_fit hinb hfr hfit₂ hfit₁) hinb hfr hfit₂ hfit₁
      fun hlt => hMultiInit hlt hinb hfr hfit₂ hfit₁
  op_sim {st₂ inp₁ outL₁ pk₁} hinv hstb hstw hfr hinb hok hfit₂ hfit₁ := by
    obtain ⟨hinw, hin_fit, hrest⟩ := hok
    have ⟨hout_fit, hextra⟩ : PackedPortFits 0 w₁ w₂ outL₁ ∧
        opExtra.elim True (fun Q => Q (unpackState rm w₁ w₂ initFr₁ st₂) inp₁ outL₁ pk₁) := by
      cases opExtra with
      | none => exact ⟨hrest, trivial⟩
      | some _ => exact hrest
    exact adjust_op_sim (Nat.le_of_lt (two_lt_of_initIn_fit hinitIn_fit)) hw₁_fit hout_width
      hinv hstb hstw hfr hinb hinw hin_fit hout_fit hfit₂
      fun hlt => hMultiOp hlt hinv hfr hinb hinw hin_fit hout_fit hextra hfit₂ hfit₁

/-- Computable strict (`qInit = 0`, `qOp = 0`) deterministic specialization of `adjustDSSimWith` via
`compileMulti` (backing `adjustDSCode isExact C P`, with dilation `adjustStepFactor`). Because
`compileMulti` installs a faulting placeholder for `Atom.rand`, `hinit_halts` and `opCallOk`'s
fourth conjunct require a deterministic `Halts` witness when `w₂ < w₁` (allowing unreached
`Atom.rand` nodes in untaken branches). -/
@[expose] def adjustDSSim {isExact : Bool} {rm : ResizeMode} {C r w₁ w₂ : ℕ}
    (P : DSCode rm (wordBasis isExact) r)
    (outW₁ initFr₁ initPk₁ initOutLen₁ : ℕ) (initIn₁ : Cslib.WordRAM.AddressSpace)
    (hC : w₂ < w₁ → w₁ ≤ C * w₂)
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : initIn₁.width = w₁)
    (hout_width : outW₁ = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ initIn₁.frontier)
    (hinitOut_fit : Fits w₂ (stateBase rm + packedWords initPk₁ w₁ w₂) →
      PackedPortFits 0 w₁ w₂ initOutLen₁)
    (hinit_halts : w₂ < w₁ → initIn₁.Bounded → initFr₁ ≤ initPk₁ →
      Fits w₂ (stateBase rm + packedWords initPk₁ w₁ w₂) → Fits w₁ initPk₁ →
      ∃ T : ℕ, Halts w₁ P.initProg
        ⟨0, .init (callStore (zeroAddressSpace w₁ initFr₁) initIn₁ outW₁ initOutLen₁)⟩
        (fun _ => True) T) :
    DSSim w₁ w₂ w₁ w₂ outW₁ w₂ P (adjustDSCode isExact C P)
      initFr₁ initPk₁ initOutLen₁ initIn₁ :=
  adjustDSSimWith (fun readState => compileMulti isExact C portIdx (callBase rm readState))
    P outW₁ initFr₁ initPk₁ initOutLen₁ initIn₁
    (asMultiStepFactor C (asMaxConstBits P.initCode))
    (asMultiStepFactor C (asMaxConstBits P.opCode))
    0 0 zero_lt_one zero_lt_one
    (some fun st₁ inp₁ outL₁ _ => w₂ < w₁ → ∃ T : ℕ,
      Halts w₁ P.opProg ⟨0, .init (callStore st₁ inp₁ outW₁ outL₁)⟩ (fun _ => True) T)
    hw₁_fit (fun _ _ _ _ => hinitIn_width) hout_width hinitIn_fit
    (fun _ _ hfit₂ _ => hinitOut_fit hfit₂)
    (fun hlt hinb hfr hfit₂ hfit₁ => by
      exact compileMulti_armSim (Nat.le_of_lt (two_lt_of_initIn_fit hinitIn_fit)) (hC hlt)
        (hout_width ▸ hinit_halts hlt hinb hfr hfit₂ hfit₁))
    (fun hlt _ _ _ _ _ _ hhalts _ _ => by
      exact compileMulti_armSim (Nat.le_of_lt (two_lt_of_initIn_fit hinitIn_fit)) (hC hlt)
        (hout_width ▸ hhalts hlt))

/-- Lift a deterministic three-address-space `StateTransitionImpl` at uniform width `w₁` over
`wordBasis isExact` to width `w₂` over `Basis.exact` using the uniform compiled pair
`adjustDSCode isExact C P`, via `adjustDSSim` and `DSSim.liftDet`, parametric in `rm : ResizeMode`
(`.fixed` and `.full`) and `isExact : Bool`.

The `4`-word initialization header requirement `hinitIn_fit` implies `3 ≤ w₂`, and
`cert.initFrontier` is arbitrary. In both modes `initFrontier` is
`packedWords cert.initFrontier w₁ w₂` (preserving `initFrontier = 0` when `cert.initFrontier = 0`):
on `.full`, `initCode` grows one zero-initialized `.state` cell (accounted for in
`adjustCallOverhead .full true`), while `initPeak`, `spaceBound`, and `peakSpaceBound` include
`stateBase rm`. The lifted representation invariant pairs
`PackedStateInv rm w₁ w₂ cert.initFrontier st'` with
`cert.rep s (unpackState rm w₁ w₂ cert.initFrontier st')`.
Both `hfit₀_w₁` and `hpeak_w₁` are guarded by `w₁ < w₂` (when
`w₂ ≤ w₁`, the source fit follows from the packed target peak fit via `le_packedWords_of_le`), and
both `hC` and `hw₁_fit` are guarded by `w₂ < w₁` (when `w₁ ≤ w₂`, the single-word branch runs and
`Fits w₂ w₁` follows from `fits_self w₂`). -/
@[expose] def adjustStateTransition {isExact : Bool} {rm : ResizeMode}
    {C r w₁ w₂ : ℕ} {P : DSCode rm (wordBasis isExact) r}
    {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ w₁ s₀)
    (hC : w₂ < w₁ → w₁ ≤ C * w₂)
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : cert.initInput.width = w₁)
    (hout_width : cert.outWidth = w₁)
    (henc_width : ∀ {s} (o : D.Op), D.valid s o → (cert.encodeOp o).width = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ cert.initInput.frontier)
    (hinitOut_fit : Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      PackedPortFits 0 w₁ w₂ cert.initOutLen)
    (hfit₀_w₁ : w₁ < w₂ → Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      Fits w₁ cert.initPeak)
    (hopIn_fit : ∀ {s} (o : D.Op), D.valid s o →
      Fits w₂ (stateBase rm + packedWords (cert.peakSpaceBound s o) w₁ w₂) →
      PackedPortFits (inputBase (opReadState rm)) w₁ w₂ (cert.encodeOp o).frontier)
    (hopOut_fit : ∀ {s} (o : D.Op), D.valid s o →
      Fits w₂ (stateBase rm + packedWords (cert.peakSpaceBound s o) w₁ w₂) →
      PackedPortFits 0 w₁ w₂ (cert.outLen o))
    (hpeak_w₁ : w₁ < w₂ → ∀ {s st} (o : D.Op), cert.rep s st → D.valid s o →
      Fits w₂ (stateBase rm + packedWords (cert.peakSpaceBound s o) w₁ w₂) →
      Fits w₁ (cert.peakSpaceBound s o)) :
    StateTransitionImpl (adjustDSCode isExact C P) D w₂ w₂ s₀ :=
  (adjustDSSim P cert.outWidth cert.initFrontier cert.initPeak cert.initOutLen cert.initInput
    hC hw₁_fit hinitIn_width hout_width hinitIn_fit hinitOut_fit
    (fun _ _ _ _ hf =>
      let ⟨_, he, _⟩ := cert.init_exec hf
      ⟨cert.initTime + 1, he.mono (fun _ _ _ => trivial) le_rfl⟩)).liftDet cert
    (fun hfit₀ => by
      exact (fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
        hfit₀ (fun hlt => hfit₀_w₁ hlt hfit₀)).1)
    (fun _ _ o hrep hv hfit => by
      have hfit₁ := (fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
        hfit (fun hlt => hpeak_w₁ hlt o hrep hv hfit)).1
      refine ⟨hfit₁, henc_width o hv, hopIn_fit o hv hfit, hopOut_fit o hv hfit, fun _ => ?_⟩
      obtain ⟨_, _, _, n, he, _⟩ := cert.step_exec o hrep hv hfit₁
      exact ⟨n + 1, he.mono (fun _ _ _ => trivial) le_rfl⟩)

/-! ## Non-vacuity and boundary witnesses -/

section Examples

private abbrev exCellSpec (w : ℕ) : StateTransitionSpec where
  State := ℕ
  Op := ℕ
  Result _ := ℕ
  valid _ o := Fits w o
  step _ o s' a := s' = o ∧ a = o

private def exCellCode (rm : ResizeMode) (isExact : Bool) : DSCode rm (wordBasis isExact) 2 where
  initCode := initStateHeaderCode rm le_rfl
  opCode :=
    .seq (.op (.load 1 .input 0)) <|
    .seq (.op (.store .state rfl 0 1)) <|
    .op (.store .output rfl 0 1)

private theorem exCell_init_exec (rm : ResizeMode) (isExact : Bool) (w : ℕ) (hfit : Fits w 1) :
    ∃ fin : AddressSpaceStore ThreeAddressSpacePort,
      HaltsPeak w (exCellCode rm isExact).initProg
        ⟨0, .init (callStore (zeroAddressSpace w (1 - stateBase rm)) (.empty w) w 0)⟩
        (fun store pk => store = fin ∧ ∀ p, pk p ≤ threeAddressSpacePeak 1 0 0 p)
        (2 * stateBase rm + 1) ∧
      ((fin .state).Bounded ∧ (fin .state).width = w ∧
        (fin .state).frontier = 1 ∧ (fin .state).mem 0 = 0) ∧
      0 ≤ 0 := by
  have hsum : stateBase rm + (1 - stateBase rm) = 1 := by cases rm <;> rfl
  have he := initStateHeaderCode_exec (B := wordBasis isExact) (m := 1 - stateBase rm) rm
    le_rfl (.empty w) 0 (hsum.symm ▸ hfit)
  dsimp only at he
  rw [hsum] at he
  refine ⟨_, he.program_halts.mono (fun _ pk ⟨_, hs, rfl, hpk⟩ => ⟨hs.symm, fun p => ?_⟩) le_rfl,
    ⟨bounded_zeroAddressSpace w 1, rfl, rfl, rfl⟩, le_rfl⟩
  exact (hpk p).trans (by cases p <;> exact le_rfl)

private theorem exCell_step_exec (rm : ResizeMode) (isExact : Bool) (w : ℕ)
    {s : ℕ} {st : Cslib.WordRAM.AddressSpace} (o : ℕ)
    (hr : st.Bounded ∧ st.width = w ∧ st.frontier = 1 ∧ st.mem 0 = s) (hv : Fits w o) :
    ∃ (fin : AddressSpaceStore ThreeAddressSpacePort) (s' a n : ℕ),
      HaltsPeak w (exCellCode rm isExact).opProg
        ⟨0, .init (callStore st (.ofList w [o]) w 1)⟩
        (fun store pk => store = fin ∧ ∀ p, pk p ≤ threeAddressSpacePeak 1 1 1 p) (n + 1) ∧
      (s' = o ∧ a = o) ∧ (fin .output).read? 0 = some a ∧
      ((fin .state).Bounded ∧ (fin .state).width = w ∧
        (fin .state).frontier = 1 ∧ (fin .state).mem 0 = s') ∧
      n + 0 ≤ 3 + 0 := by
  obtain ⟨hb, hw, hf, _⟩ := hr
  let x0 : Data ThreeAddressSpacePort 2 := .init (callStore st (.ofList w [o]) w 1)
  have e0 := CodeExecPeak.load (σ := ThreeAddressSpaceSig (.readWrite rm))
    (B := wordBasis isExact) (w := w) (x := x0) (d := 1) (a := 0) (t := .input)
    (show 0 < 1 by decide) (show Fits w o from hv)
  have e1 := CodeExecPeak.store (σ := ThreeAddressSpaceSig (.readWrite rm))
    (B := wordBasis isExact) (w := w) (x := x0.set 1 o) (t := .state) (ht := rfl)
    (a := 0) (s := 1)
    (by simp [x0, Data.set, Data.init, callStore, threeAddressSpaceStore, packDSStore, hf])
    (by simpa [x0, Data.set, Data.init, callStore, threeAddressSpaceStore, packDSStore, hw]
      using (show Fits w o from hv))
  have e2 := CodeExecPeak.store (σ := ThreeAddressSpaceSig (.readWrite rm))
    (B := wordBasis isExact) (w := w) (x := (x0.set 1 o).write .state 0 o) (t := .output)
    (ht := rfl) (a := 0) (s := 1)
    (by simp [x0, Data.set, Data.init, callStore, threeAddressSpaceStore, packDSStore,
      zeroAddressSpace])
    (by simpa [x0, Data.set, Data.init, callStore, threeAddressSpaceStore, packDSStore,
      zeroAddressSpace] using (show Fits w o from hv))
  have hrun := CodeExecPeak.seq_eq_same e0 (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e1 (fun p => by
      rw [Data.write_frontier]
      exact le_rfl) e2
  have hx0b : x0.Bounded w := Data.bounded_init w (bounded_callStore hb
    (Cslib.WordRAM.AddressSpace.bounded_ofList_iff.mpr fun _ hx =>
      List.mem_singleton.mp hx ▸ hv))
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (hrun.post_bounded hx0b).exists_post
  refine ⟨_, o, o, 3,
    hrun.program_halts.mono (fun _ pk ⟨_, hs, rfl, hpk⟩ => ⟨hs.symm, fun p => ?_⟩) le_rfl,
    ⟨rfl, rfl⟩, ?_, ⟨hyb.2 .state, ?_, ?_, ?_⟩, le_rfl⟩
  · rw [hpk p]
    cases p <;> simp [x0, Data.set, Data.init, callStore, threeAddressSpaceStore, packDSStore,
      hf, threeAddressSpacePeak, Cslib.WordRAM.AddressSpace.ofList, zeroAddressSpace]
  · simp [Cslib.WordRAM.AddressSpace.read?, x0, Data.set, Data.init, callStore,
      threeAddressSpaceStore, packDSStore, zeroAddressSpace]
  · simp [x0, Data.set, Data.init, callStore, threeAddressSpaceStore, packDSStore, hw]
  · simp [x0, Data.set, Data.init, callStore, threeAddressSpaceStore, packDSStore, hf]
  · simp [Data.write, Data.setAddressSpace, x0, Data.set, Data.init]

private abbrev exCellCert (rm : ResizeMode) (isExact : Bool) (w : ℕ) :
    StateTransitionImpl (exCellCode rm isExact) (exCellSpec w) w w 0 where
  spaceBound _ := 1
  peakSpaceBound _ _ := 1
  initFrontier := 1 - stateBase rm
  initPeak := 1
  initTime := 2 * stateBase rm
  charge _ _ := 3
  rep s st := st.Bounded ∧ st.width = w ∧ st.frontier = 1 ∧ st.mem 0 = s
  initInput := .empty w
  encodeOp o := .ofList w [o]
  outLen _ := 1
  decodeOp _ out := out.read? 0
  initInput_bounded := Cslib.WordRAM.AddressSpace.bounded_empty w
  encodeOp_bounded _ hv := Cslib.WordRAM.AddressSpace.bounded_ofList_iff.mpr fun _ hx =>
    List.mem_singleton.mp hx ▸ hv
  bounded hr := ⟨hr.1, hr.2.1⟩
  frontier_le hr := hr.2.2.1.le
  init_exec := exCell_init_exec rm isExact w
  step_exec o hr hv _ := exCell_step_exec rm isExact w o hr hv

private abbrev exCellGrowCert (C : ℕ) (isExact : Bool) :
    StateTransitionImpl (adjustDSCode isExact C (exCellCode .full isExact))
      (exCellSpec 2) 4 4 0 :=
  adjustStateTransition (C := C) (w₂ := 4) (exCellCert .full isExact 2)
    (fun h => by omega) (fun h => by omega) rfl rfl (fun _ _ => rfl)
    (show PackedPortFits (inputBase true) 2 4 0 from ⟨by decide, fun _ => by decide⟩)
    (fun _ => show PackedPortFits 0 2 4 0 from ⟨by decide, fun _ => by decide⟩)
    (fun _ _ => show Fits 2 1 by decide)
    (fun _ _ _ => show PackedPortFits (inputBase false) 2 4 1 from ⟨by decide, fun _ => by decide⟩)
    (fun _ _ _ => show PackedPortFits 0 2 4 1 from ⟨by decide, fun _ => by decide⟩)
    (fun _ {_ _} _ _ _ _ => show Fits 2 1 by decide)

-- Uniform `.full` witness: one `adjustDSCode isExact 2` runs in both growing (`2 -> 4`) and
-- shrinking (`5 -> 3`, value `21 >= 2 ^ 3`) regimes via `.toStandard` and `seq_program_amortized`.
private example (isExact : Bool) :
    let P := (adjustDSCode isExact 2 (exCellCode .full isExact)).toStandard
    let C₁ : StateTransitionImpl P (exCellSpec 2) 4 4 0 := (exCellGrowCert 2 isExact).toStandard
    let C₂ : StateTransitionImpl P (exCellSpec 5) 3 3 0 :=
      (adjustStateTransition (C := 2) (w₂ := 3) (exCellCert .full isExact 5)
        (fun _ => by decide) (fun _ => by decide) rfl rfl (fun _ _ => rfl)
        (show PackedPortFits (inputBase true) 5 3 0 from ⟨by decide, fun h => by omega⟩)
        (fun _ => show PackedPortFits 0 5 3 0 from ⟨by decide, fun h => by omega⟩)
        (fun h => by omega)
        (fun _ _ _ =>
          show PackedPortFits (inputBase false) 5 3 1 from ⟨by decide, fun h => by omega⟩)
        (fun _ _ _ => show PackedPortFits 0 5 3 1 from ⟨by decide, fun h => by omega⟩)
        (fun h => by omega)).toStandard
    (C₁.initFrontier = 0 ∧ C₁.spaceBound 0 = 2 ∧ C₁.peakSpaceBound 0 3 = 2 ∧
      ∃ fin₀ tr s_fin st_fin t,
        HaltsPeak 4 P.initProg (.init C₁.initStore)
          (fun s pk => s = fin₀ ∧ ∀ p, pk p ≤ C₁.initPeakBound p) (C₁.initTime + 1) ∧
        C₁.ExecProgramSteps P.opProg 0 (fin₀ .state) [3] tr s_fin st_fin t ∧
        tr = [⟨3, 3, 3⟩]) ∧
    (C₂.initFrontier = 0 ∧ C₂.spaceBound 0 = 3 ∧ C₂.peakSpaceBound 0 21 = 3 ∧
      ∃ fin₀ tr s_fin st_fin t,
        HaltsPeak 3 P.initProg (.init C₂.initStore)
          (fun s pk => s = fin₀ ∧ ∀ p, pk p ≤ C₂.initPeakBound p) (C₂.initTime + 1) ∧
        C₂.ExecProgramSteps P.opProg 0 (fin₀ .state) [21] tr s_fin st_fin t ∧
        tr = [⟨21, 21, 21⟩]) := by
  intro P C₁ C₂
  have hf1 : Fits 4 (stateBase .full + packedWords 1 2 4) := by decide
  have hf2 : Fits 3 (stateBase .full + packedWords 1 5 3) := by decide
  obtain ⟨f₁, tr₁, s₁, st₁, t₁, hi₁, _, hs₁, _, _, _, _⟩ :=
    C₁.seq_program_amortized [3] hf1 ⟨show Fits 2 3 by decide, fun _ _ _ => trivial⟩
      ⟨hf1, fun _ _ _ => trivial⟩
  obtain ⟨f₂, tr₂, s₂, st₂, t₂, hi₂, _, hs₂, _, _, _, _⟩ :=
    C₂.seq_program_amortized [21] hf2 ⟨show Fits 5 21 by decide, fun _ _ _ => trivial⟩
      ⟨hf2, fun _ _ _ => trivial⟩
  have hb1 : stateBase .full + packedWords 1 2 4 = 2 := by decide
  have hb2 : stateBase .full + packedWords 1 5 3 = 3 := by decide
  refine ⟨⟨show packedWords 0 2 4 = 0 by decide, hb1, hb1, f₁, tr₁, s₁, st₁, t₁, hi₁, hs₁, ?_⟩,
    ⟨show packedWords 0 5 3 = 0 by decide, hb2, hb2, f₂, tr₂, s₂, st₂, t₂, hi₂, hs₂, ?_⟩⟩
  · cases hs₁ with
    | cons _ hstep _ _ hrest =>
      cases hrest
      obtain ⟨rfl, rfl⟩ := hstep
      rfl
  · cases hs₂ with
    | cons _ hstep _ _ hrest =>
      cases hrest
      obtain ⟨rfl, rfl⟩ := hstep
      rfl

-- Growing-only witness with `C = 0` (`0 < w₁ = 2 <= 4 = w₂`), exercising the `w₂ < w₁` guard on
-- `hC`.
private example (isExact : Bool) :
    let P := adjustDSCode isExact 0 (exCellCode .full isExact)
    let C : StateTransitionImpl P (exCellSpec 2) 4 4 0 := exCellGrowCert 0 isExact
    C.initFrontier = 0 ∧ Fits 4 C.initPeak ∧
      ∃ fin₀ : AddressSpaceStore ThreeAddressSpacePort,
        HaltsPeak 4 P.initProg (.init C.initStore)
          (fun s pk => s = fin₀ ∧ ∀ p, pk p ≤ C.initPeakBound p) (C.initTime + 1) ∧
        C.rep 0 (fin₀ .state) := by
  intro P C
  have hfit : Fits 4 C.initPeak := show Fits 4 (stateBase .full + packedWords 1 2 4) by decide
  obtain ⟨fin₀, he₀, hr₀, _⟩ := C.init_exec hfit
  exact ⟨show packedWords 0 2 4 = 0 by decide, hfit, fin₀, he₀, hr₀⟩

-- `.fixed` witness with `initFrontier = 1` (`5 -> 3`): zero header slack on `.state` and recovery
-- of `initFrontier` from `.input[3]` across `init_exec` and `step_exec`.
private example (isExact : Bool) :
    let P := adjustDSCode isExact 2 (exCellCode .fixed isExact)
    let C : StateTransitionImpl P (exCellSpec 5) 3 3 0 :=
      adjustStateTransition (C := 2) (w₂ := 3) (exCellCert .fixed isExact 5)
        (fun _ => by decide) (fun _ => by decide) rfl rfl (fun _ _ => rfl)
        (show PackedPortFits (inputBase true) 5 3 0 from ⟨by decide, fun h => by omega⟩)
        (fun _ => show PackedPortFits 0 5 3 0 from ⟨by decide, fun h => by omega⟩)
        (fun h => by omega)
        (fun _ _ _ =>
          show PackedPortFits (inputBase true) 5 3 1 from ⟨by decide, fun h => by omega⟩)
        (fun _ _ _ => show PackedPortFits 0 5 3 1 from ⟨by decide, fun h => by omega⟩)
        (fun h => by omega)
    stateBase .fixed = 0 ∧ C.initFrontier = 2 ∧ C.spaceBound 0 = 2 ∧ Fits 3 C.initPeak ∧
      ∃ (fin₀ fin₁ : AddressSpaceStore ThreeAddressSpacePort) (n : ℕ),
        HaltsPeak 3 P.initProg (.init C.initStore)
          (fun s pk => s = fin₀ ∧ ∀ p, pk p ≤ C.initPeakBound p) (C.initTime + 1) ∧
        HaltsPeak 3 P.opProg (.init (C.opStore 21 (fin₀ .state)))
          (fun s pk => s = fin₁ ∧ ∀ p, pk p ≤ C.opPeakBound 0 21 p) (n + 1) ∧
        C.decodeOp 21 (fin₁ .output) = some 21 ∧
        (fin₁ .state).frontier = 2 := by
  intro P C
  have hf : Fits 3 (stateBase .fixed + packedWords 1 5 3) := by decide
  have hb : stateBase .fixed + packedWords 1 5 3 = 2 := by decide
  obtain ⟨fin₀, he₀, hr₀, _⟩ := C.init_exec hf
  obtain ⟨fin₁, _, a, n, he₁, ⟨_, rfl⟩, hdec, ⟨⟨_, hsteq⟩, _⟩, _⟩ :=
    C.step_exec 21 hr₀ (show Fits 5 21 by decide) hf
  exact ⟨rfl, show packedWords 1 5 3 = 2 by decide, hb, hf, fin₀, fin₁, n, he₀, he₁, hdec,
    (congrArg Cslib.WordRAM.AddressSpace.frontier hsteq).trans hb⟩

private abbrev exZeroSpec : StateTransitionSpec where
  State := Unit
  Op := Unit
  Result _ := Unit
  valid _ _ := True
  step _ _ _ _ := True

private noncomputable abbrev exZeroCert (isExact : Bool) :
    StateTransitionImpl (⟨.skip, .skip⟩ : DSCode .fixed (wordBasis isExact) 0)
      exZeroSpec 0 0 () where
  spaceBound _ := 0
  peakSpaceBound _ _ := 0
  initTime := 0
  charge _ _ := 0
  rep _ st := st.Bounded ∧ st.width = 0 ∧ st.frontier = 0
  initInput := .empty 0
  encodeOp _ := .empty 0
  outLen _ := 0
  decodeOp _ _ := some ()
  initInput_bounded := Cslib.WordRAM.AddressSpace.bounded_empty 0
  encodeOp_bounded _ _ := Cslib.WordRAM.AddressSpace.bounded_empty 0
  bounded hr := ⟨hr.1, hr.2.1⟩
  frontier_le hr := hr.2.2.le
  init_exec _ := ⟨_, .halt rfl ⟨rfl, fun p => by cases p <;> exact le_rfl⟩,
    ⟨bounded_zeroAddressSpace 0 0, rfl, rfl⟩, le_rfl⟩
  step_exec _ hr _ _ := ⟨_, (), (), 0, .halt rfl ⟨rfl, fun p => by
    cases p
    · exact hr.2.2.le
    · exact le_rfl
    · exact le_rfl⟩, trivial, rfl, hr, le_rfl⟩

-- Boundary witness: `w₁ = 0`, `C = 0`, `r = 0`, `w₂ = 3`, `spaceBound = 0`.
private example (isExact : Bool) :
    let P := adjustDSCode isExact 0 (⟨.skip, .skip⟩ : DSCode .fixed (wordBasis isExact) 0)
    let C : StateTransitionImpl P exZeroSpec 3 3 () :=
      adjustStateTransition (C := 0) (w₂ := 3) (exZeroCert isExact)
        (fun h => by omega) (fun h => by omega) rfl rfl (fun _ _ => rfl)
        (show PackedPortFits (inputBase true) 0 3 0 from ⟨by decide, fun _ => by decide⟩)
        (fun _ => show PackedPortFits 0 0 3 0 from ⟨by decide, fun _ => by decide⟩)
        (fun _ _ => show Fits 0 0 by decide)
        (fun _ _ _ =>
          show PackedPortFits (inputBase true) 0 3 0 from ⟨by decide, fun _ => by decide⟩)
        (fun _ _ _ => show PackedPortFits 0 0 3 0 from ⟨by decide, fun _ => by decide⟩)
        (fun _ {_ _} _ _ _ _ => show Fits 0 0 by decide)
    C.initFrontier = 0 ∧ C.spaceBound () = 0 ∧ Fits 3 C.initPeak ∧
      ∃ fin₀ : AddressSpaceStore ThreeAddressSpacePort,
        HaltsPeak 3 P.initProg (.init C.initStore)
          (fun s pk => s = fin₀ ∧ ∀ p, pk p ≤ C.initPeakBound p) (C.initTime + 1) ∧
        C.rep () (fin₀ .state) := by
  intro P C
  have hfit : Fits 3 C.initPeak := show Fits 3 (stateBase .fixed + packedWords 0 0 3) by decide
  obtain ⟨fin₀, he₀, hr₀, _⟩ := C.init_exec hfit
  exact ⟨show packedWords 0 0 3 = 0 by decide,
    show stateBase .fixed + packedWords 0 0 3 = 0 by decide, hfit, fin₀, he₀, hr₀⟩

end Examples

end Cslib.DataStructure.WordRAM.AddressSpace.WordSize

end

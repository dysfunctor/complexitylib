/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Concat
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Sim
public import CslibFrontier.DataStructure.WordRAM.FourRussians.AddressSpace.TableBank
import CslibFrontier.Computability.WordRAM.AddressSpace.Rename
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Tactic.Fits

/-!
# Four-Russians elimination for three-address-space `StateTransitionImpl`

Compiles deterministic (`AddressSpace.StateTransitionImpl`) and seed-coupled randomized
(`AddressSpace.Randomized.StateTransitionImpl`) data-structure implementations over a
`MixedOpFamily` into plain `Basis.standard` implementations, uniformly over `rm : ResizeMode`
(`.fixed` and `.full`) for any persistent `.state` cell width `stateWidth` (requiring
`w ≤ stateWidth` only when initialization fits).

The compilation composes three existing layers:

1. `compileMixedCode` and `buildTableCode` (`FourRussians.AddressSpace.TableBank`) lower mixed
   operations to `Basis.standard` with a separate read-only, word-aligned table bank at port `none`
   of length `L = tableLen rm B Lc Lf` (holding the `hdrW qTab = 4 * qTab + 1` environment words and
   the lookup tables).
2. `concatInitPrefix`, `concatCallCode`, and `concatAdapters` (`AddressSpace.Concat`) pack the
   table bank and the source `.state` bank into the single backing `.state` port, storing `L` in
   cell `0`, the table bank in `[1, 1 + L)`, and the source `.state` in `[1 + L, frontier)`.
   During initialization, a nonempty trailing `.input` suffix is hidden via
   `AddressSpaceAdapter.fixedSlice`. An empty suffix uses `AddressSpaceAdapter.passthrough` so no
   `Fits` bound on `initInput.frontier` is required.
3. `tableBankDSSim` packages the composed initialization and operation `WrappedSim` witnesses as a
   single computable `DSSim` certificate, lifted via `DSSim.liftDet` and `DSSim.liftRand`.

In `.full` mode, initialization grows the table bank and its transient evaluation scratch and
shrinks the scratch away before running the source `initCode`, so `extra = 1 + (hdrW qTab +
B.extraWords Lc Lf)` enters only `initPeak` while resting `spaceBound` and `peakSpaceBound` shift by
`len = 1 + L`. In `.fixed` mode, `len = extra` and the table bank is built inside a pre-allocated
zeroed prefix. Each operation begins with the 3-step `concatPrologue` loading `L` from `.state[0]`,
so `charge` becomes `K * C.charge + 3` while `initPotential` and `potential` scale by
`K = 3 * tableStepFactor qTab nScr K₀`, and `outWidth`, `initOutLen`, `encodeOp`, `outLen`, and
`decodeOp` stay unchanged.

For mixed `(Lc, Lf)` elimination, the runtime triple `[Lc, Lf, w]` is appended to `C.initInput` and
read by `loadInitParamsCode` (skipping `Lc` when no sub-table is compatible, and deriving
`Fits w Lc` from the init peak fit otherwise, so callers need not supply `Fits w Lc`),
preserving `¬ReadsWidth` independently on `initCode` and `opCode`.
The overhead bounds on `extra` and `build` hold independently of `Fits`. All results here are
original library infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.capDSCode`: tags an uncapped `DSCode` over
  `F.toBasis B none none` with runtime lookup-table caps `(Lc, Lf)`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapInitFrontier`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapInitPeak`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapInitTime`: initial `.state` frontier,
  peak initialization `.state` frontier, and initialization prologue step bound of a wrapped
  `DSCode` in resize mode `rm`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapDSCode`: wraps an uncapped
  `MixedOpFamily` `DSCode` into `Basis.standard` with `subAuxCount qTab mScr + 6` extra registers.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.LoadsInitParams`: contract for a
  deterministic parameter-loading prefix populating `(subLcReg, subLfReg, subWReg)`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.tableBankDSSim`: computable `DSSim`
  certificate relating `capDSCode Lc Lf P` to `wrapDSCode`.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapDSCode_init_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrapDSCode_op_not_readsWidth`:
  preservation of `¬ReadsWidth` on `wrapDSCode.initCode` and `wrapDSCode.opCode`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.wrap_overhead_bounds`: single-constant
  bound absorbing header words, table-build dilation, and parameter loading against any scale
  `X ≥ 1`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimMixed_stateTransition`: deterministic
  three-address-space Four-Russians elimination for `AddressSpace.StateTransitionImpl`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.elimMixed_randStateTransition`: randomized
  three-address-space Four-Russians elimination for `AddressSpace.Randomized.StateTransitionImpl`,
  preserving `Seed`, `seedLaw`, `seedSlack`, and `singleState`.

## Implementation notes

`wrapDSCode` is kept non-exposed so the 6-register concatenation layout and initialization adapter
family stay private. `wrapDSCode_init_not_readsWidth`, `wrapDSCode_op_not_readsWidth`, and the
exposed `tableBankDSSim` provide its external interface for
`FourRussians.AddressSpace.StateTransitionFriendly` and downstream `DSSim` lifters.
`exists_mixed_ctx`, `mixed_loads_init_params`, and `initParams_triple_fits` are exported for
`FourRussians.AddressSpace.ObliviousReduce`.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians.AddressSpace

open Cslib.Program (Contains)
open Cslib.WordRAM (Basis Fits fits_self ResizeMode AddressSpaceMode AddressSpaceSig
  AddressSpaceStore)
open Cslib.WordRAM.RegisterReduce (exactAdditiveSimStandard)
open Cslib.WordRAM.FourRussians hiding capMixedCode
open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.AddressSpace.AddressSpaceAdapter (fixedSlice passthrough tailSlice)
open Cslib.DataStructure (StateTransitionSpec)
open Cslib.DataStructure.WordRAM.AddressSpace
open scoped ENNReal

universe u v z

private abbrev Port := ThreeAddressSpacePort
private abbrev Sig (rm : ResizeMode) := ThreeAddressSpaceSig (.readWrite rm)

/-! ## Code tagging, resource formulas, and wrapper -/

/-- Tag an uncapped `MixedOpFamily` `DSCode` pair with runtime table-width caps `(Lc, Lf)`. -/
@[expose] def capDSCode {rm : ResizeMode} {F : MixedOpFamily} {B : Basis} {r_ds : ℕ}
    (Lc Lf : ℕ) (P : DSCode rm (F.toBasis B none none) r_ds) :
    DSCode rm (F.toBasis B (some Lc) (some Lf)) r_ds where
  initCode := capMixedCode Lc Lf P.initCode
  opCode := capMixedCode Lc Lf P.opCode

/-- Initial `.state` frontier of a wrapped certificate in resize mode `rm`: unchanged in `.full`
mode (which grows the header and table bank during initialization) and `len + initFr` in `.fixed`
mode. -/
@[expose] def wrapInitFrontier (rm : ResizeMode) (len initFr : ℕ) : ℕ :=
  match rm with
  | .full => initFr
  | .fixed => len + initFr

/-- Peak initialization `.state` frontier of a wrapped certificate in resize mode `rm`:
`max (initFr + extra) (len + initPk)` in `.full` mode (accounting for transient evaluation scratch)
and `len + initPk` in `.fixed` mode (where scratch stays inside `len`). -/
@[expose] def wrapInitPeak (rm : ResizeMode) (len extra initFr initPk : ℕ) : ℕ :=
  match rm with
  | .full => max (initFr + extra) (len + initPk)
  | .fixed => len + initPk

/-- Upper bound on the deterministic initialization prologue steps of `wrapDSCode`, summing the
`loadT`-step parameter loader, the 3-fold dilated `buildTableCode` run inside `concatInitPrefix`,
and the 3-step `.input` slice-length calculation when `inPadLen ≠ 0`. -/
@[expose] def wrapInitTime (rm : ResizeMode) {qTab : ℕ} (B : BankSpec qTab)
    (mScr loadT inPadLen Lc Lf : ℕ) : ℕ :=
  loadT + (3 * buildTableTime rm B mScr Lc Lf + (if rm = .full then 6 else 5)) +
    (if inPadLen = 0 then 0 else 3)

private theorem readOnly_le (m : AddressSpaceMode) : .readOnly ≤ m :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

private def wrapRegs (r_c : ℕ) : ConcatRegs r_c (r_c + 6) where
  regMap := Fin.castAdd 6
  rOne := Fin.natAdd r_c 0
  rLen := Fin.natAdd r_c 1
  rTail := Fin.natAdd r_c 2
  rTmp := Fin.natAdd r_c 3
  regMap_inj := Fin.castAdd_injective r_c 6
  aux_nodup := by
    simp [Fin.ext_iff]
  disjoint_aux c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Fin.ext_iff, Fin.val_castAdd,
      Fin.val_natAdd]
    omega

private abbrev rInBase (r_c : ℕ) : Fin (r_c + 6) := Fin.natAdd r_c 4
private abbrev rInLen (r_c : ℕ) : Fin (r_c + 6) := Fin.natAdd r_c 5

private theorem natAdd_notMem_castAdd (r_c : ℕ) (k : Fin 6) :
    Fin.natAdd r_c k ∉ Set.range (wrapRegs r_c).regMap :=
  fun ⟨c, hc⟩ => Nat.ne_of_lt (Nat.lt_add_right k.val c.isLt) (congrArg Fin.val hc)

private def setInLenCode (rm : ResizeMode) (r_c inPadLen : ℕ) :
    Code (Sig rm) .standard (r_c + 6) :=
  if inPadLen = 0 then .skip
  else
    .seq (.op (.addressSpaceLen (rInLen r_c) .input)) <|
    .seq (.op (.const (wrapRegs r_c).rTmp inPadLen)) <|
    .op (.alu (.bin .sub) (rInLen r_c) ![rInLen r_c, (wrapRegs r_c).rTmp])

private def initOther (rm : ResizeMode) (r_c inPadLen : ℕ) :
    ∀ i : Port, i ≠ .state → AddressSpaceAdapter (Sig rm) (Sig rm i) .standard (r_c + 6)
  | .state, h => (h rfl).elim
  | .input, _ =>
    if inPadLen = 0 then
      AddressSpaceAdapter.passthrough ThreeAddressSpacePort.input .readOnly le_rfl .standard
        (r_c + 6)
    else
      AddressSpaceAdapter.fixedSlice ThreeAddressSpacePort.input .readOnly (readOnly_le _) le_rfl
        exactAdditiveSimStandard (rInBase r_c) (rInLen r_c) (wrapRegs r_c).rTmp
        (Fin.ne_of_val_ne (by simp [rInBase, wrapRegs]))
        (Fin.ne_of_val_ne (by simp [rInLen, wrapRegs]))
  | .output, _ =>
    AddressSpaceAdapter.passthrough ThreeAddressSpacePort.output (Sig rm .output) le_rfl .standard
      (r_c + 6)

private abbrev initAdapters (rm : ResizeMode) (r_c inPadLen : ℕ) :
    ∀ p : Option Port,
      AddressSpaceAdapter (Sig rm) (concatSig (Sig rm) .readOnly p) .standard (r_c + 6) :=
  concatAdapters .state .readOnly (readOnly_le _) (readOnly_le _) exactAdditiveSimStandard
    (wrapRegs r_c) (initOther rm r_c inPadLen)

private theorem initOther_props {rm : ResizeMode} {r_c inPadLen : ℕ}
    (i : Port) (hi : i ≠ .state) :
    (initOther rm r_c inPadLen i hi).target = i ∧
    (∀ r ∈ (initOther rm r_c inPadLen i hi).scratch, r = (wrapRegs r_c).rTmp) ∧
    (∀ r ∈ (initOther rm r_c inPadLen i hi).paramRegs,
      r ∉ Set.range (wrapRegs r_c).regMap ∧ r ≠ (wrapRegs r_c).rTmp) ∧
    (initOther rm r_c inPadLen i hi).maxSteps ≤ 3 ∧
    (initOther rm r_c inPadLen i hi).NotReadsWidth := by
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact (hi rfl).elim
  · by_cases h0 : inPadLen = 0
    · simp only [initOther, h0, ↓reduceIte]
      exact ⟨rfl, fun _ => False.elim, fun _ => False.elim, show 1 ≤ 3 by decide,
        AddressSpaceAdapter.passthrough_notReadsWidth (hcompat := le_rfl) ..⟩
    · simp only [initOther, h0, ↓reduceIte]
      refine ⟨rfl, fun _ h => h, ?_, le_rfl, AddressSpaceAdapter.fixedSlice_notReadsWidth ..⟩
      rintro r (rfl | rfl)
      · exact ⟨natAdd_notMem_castAdd r_c 4, Fin.ne_of_val_ne (by simp [rInBase, wrapRegs])⟩
      · exact ⟨natAdd_notMem_castAdd r_c 5, Fin.ne_of_val_ne (by simp [rInLen, wrapRegs])⟩
  · exact ⟨rfl, fun _ => False.elim, fun _ => False.elim, show 1 ≤ 3 by decide,
      AddressSpaceAdapter.passthrough_notReadsWidth (hcompat := le_rfl) ..⟩

private def wrapInitPrologue {rm : ResizeMode} {qTab r_ds mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    (loadParams : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr))
    (inPadLen : ℕ) : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr + 6) :=
  let r_c := r_ds + subAuxCount qTab mScr
  .seq (loadParams.rename (wrapRegs r_c).regMap) <|
  .seq (concatInitPrefix .state rm le_rfl exactAdditiveSimStandard (wrapRegs r_c)
    (buildTableCode rm () rfl r_ds B mScr hmB) (subLcReg r_ds qTab mScr)) <|
  setInLenCode rm r_c inPadLen

/-- Wrap an uncapped `MixedOpFamily` `DSCode` into `Basis.standard` by running `loadParams`,
building the lookup-table bank at `[1, 1 + L)` of `.state` with `L` stored in cell `0`, optionally
slicing off `inPadLen` trailing `.input` words during `initCode`, and running `opCode` through
`concatCallCode`. -/
def wrapDSCode {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr))
    (inPadLen : ℕ) (P : DSCode rm (F.toBasis .standard none none) r_ds) :
    DSCode rm .standard (r_ds + (subAuxCount qTab mScr + 6)) where
  initCode :=
    let r_c := r_ds + subAuxCount qTab mScr
    .seq (wrapInitPrologue L.B hmB loadParams inPadLen)
      ((adapterMacro (initAdapters rm r_c inPadLen) (wrapRegs r_c).regMap).compileCode
        (compileMixedCode hmS L.emitOp P.initCode))
  opCode :=
    concatCallCode .state .readOnly (readOnly_le _) (readOnly_le _) exactAdditiveSimStandard
      (wrapRegs (r_ds + subAuxCount qTab mScr)) (compileMixedCode hmS L.emitOp P.opCode)

/-- `wrapDSCode` preserves `¬ReadsWidth` on `initCode` whenever `loadParams` does not read the CPU
word width. -/
theorem wrapDSCode_init_not_readsWidth {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    {loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr)}
    (inPadLen : ℕ) {P : DSCode rm (F.toBasis .standard none none) r_ds}
    (hload : ¬loadParams.ReadsWidth) (h : ¬P.initCode.ReadsWidth) :
    ¬(wrapDSCode L hmB hmS loadParams inPadLen P).initCode.ReadsWidth := by
  have hset : ¬(setInLenCode rm (r_ds + subAuxCount qTab mScr) inPadLen).ReadsWidth := by
    by_cases h0 : inPadLen = 0 <;> simp [setInLenCode, h0, Op.ReadsWidth]
  simp only [wrapDSCode, wrapInitPrologue, Code.readsWidth_seq, Code.readsWidth_rename, not_or]
  exact ⟨⟨hload, concatInitPrefix_not_readsWidth _ _ _ _ _ _
      (buildTableCode_not_readsWidth _ _ _ _ _ _ _), hset⟩,
    adapterMacro_compileCode_not_readsWidth _
      (concatAdapters_notReadsWidth _ _ _ _ _ _ _ fun i hi => (initOther_props i hi).2.2.2.2)
      (compileMixedCode_not_readsWidth hmS L.hnw h)⟩

/-- `wrapDSCode` preserves `¬ReadsWidth` on `opCode`. -/
theorem wrapDSCode_op_not_readsWidth {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr))
    (inPadLen : ℕ) {P : DSCode rm (F.toBasis .standard none none) r_ds}
    (h : ¬P.opCode.ReadsWidth) :
    ¬(wrapDSCode L hmB hmS loadParams inPadLen P).opCode.ReadsWidth :=
  concatCallCode_not_readsWidth _ _ _ _ _ _ (compileMixedCode_not_readsWidth hmS L.hnw h)

/-- Contract for a deterministic parameter-loading prefix `loadParams` run from `Data.init st`:
within `loadT` steps and without changing any address space or exceeding entry frontiers, it leaves
all registers `w`-fitting, keeps all `r_ds` source registers `0`, and stores `(Lc, Lf, w)` in
`(subLcReg, subLfReg, subWReg)`. -/
@[expose] def LoadsInitParams {rm : ResizeMode} {r_ds qTab mScr : ℕ}
    (w Lc Lf loadT : ℕ)
    (loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr))
    (st : AddressSpaceStore ThreeAddressSpacePort) : Prop :=
  ∃ y : Data ThreeAddressSpacePort (r_ds + subAuxCount qTab mScr),
    CodeExecPeak w loadParams (Data.init st)
      (fun z pk => z = y ∧ ∀ p, pk p = (st p).frontier) loadT ∧
    y.addressSpaces = st ∧ (∀ i, Fits w (y.regs i)) ∧
    y.regs (subLcReg r_ds qTab mScr) = Lc ∧
    y.regs (subLfReg r_ds qTab mScr) = Lf ∧
    y.regs (subWReg r_ds qTab mScr) = w ∧
    ∀ i : Fin r_ds, y.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0

/-- Absorb the cell-0 header, environment header, 3-fold dilated `buildTableTime`, `.input` slice
setup, and `loadT`-step parameter loader into one multiplicative constant against any real scale
`X ≥ 1`, reusing `BankSpec.extraWords_le_buildTime`. -/
theorem wrap_overhead_bounds {rm : ResizeMode} {qTab mScr C₀ loadT inPadLen Lc Lf : ℕ}
    (B : BankSpec qTab) {X : ℝ} (hX : 1 ≤ X)
    (hbt : ((B.buildTime Lc Lf + bankSpanTime qTab + mScr : ℕ) : ℝ) ≤ (C₀ : ℝ) * X) :
    ((1 + (hdrW qTab + B.extraWords Lc Lf) : ℕ) : ℝ) ≤
      ((27 * C₀ + 21 * hdrW qTab + 60 + loadT : ℕ) : ℝ) * X ∧
    ((wrapInitTime rm B mScr loadT inPadLen Lc Lf : ℕ) : ℝ) ≤
      ((27 * C₀ + 21 * hdrW qTab + 60 + loadT : ℕ) : ℝ) * X := by
  let bt := B.buildTime Lc Lf + bankSpanTime qTab + mScr
  let k := 21 * hdrW qTab + 60 + loadT
  have hex_bt := B.extraWords_le_buildTime Lc Lf
  have hM : ((27 * bt + k : ℕ) : ℝ) ≤ ((27 * C₀ + 21 * hdrW qTab + 60 + loadT : ℕ) : ℝ) * X := by
    have hk : (k : ℝ) ≤ (k : ℝ) * X := le_mul_of_one_le_right (Nat.cast_nonneg k) hX
    have h27 : (27 : ℝ) * (bt : ℝ) ≤ 27 * ((C₀ : ℝ) * X) := by linarith
    calc ((27 * bt + k : ℕ) : ℝ) = 27 * (bt : ℝ) + (k : ℝ) := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ 27 * ((C₀ : ℝ) * X) + (k : ℝ) * X := add_le_add h27 hk
      _ = ((27 * C₀ + 21 * hdrW qTab + 60 + loadT : ℕ) : ℝ) * X := by
            simp only [k, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            ring
  have hex_le : 1 + (hdrW qTab + B.extraWords Lc Lf) ≤ 27 * bt + k := by
    dsimp only [bt, k]
    omega
  have htm_le : wrapInitTime rm B mScr loadT inPadLen Lc Lf ≤ 27 * bt + k := by
    cases rm <;>
      dsimp only [bt, k, wrapInitTime, buildTableTime, hdrW, subAuxCount,
        BankSpec.extraWords] at hex_bt ⊢ <;>
      split_ifs <;> omega
  exact ⟨(Nat.cast_le.mpr hex_le).trans hM, (Nat.cast_le.mpr htm_le).trans hM⟩

/-! ## Initialization prologue and adapter simulation -/

private def subprogToStepSimHalt {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ exitPc : ℕ}
    {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}
    (S : SubprogSim w₁ w₂ p₁ p₂ exitPc) (hhalt : p₂[exitPc]? = some .halt)
    (ExitRel : AddressSpaceStore ι₁ → AddressSpaceStore ι₂ → Prop)
    (hexit : ∀ {y₁ y₂}, S.ExitRel y₁ y₂ → ExitRel y₁.addressSpaces y₂.addressSpaces) :
    StepSim w₁ w₂ p₁ p₂ :=
  S.toStepSim 1 ExitRel fun {_ y₂} h _ hfr =>
    ⟨y₂.addressSpaces, .halt hhalt ⟨rfl, hfr⟩, hexit h⟩

private theorem compileMixed_cap_contains_and_halt {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr Lc Lf : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (hmS : nScr ≤ mScr)
    (c : Code (Sig rm) (F.toBasis .standard none none) r_ds) :
    Contains (compileMixedCode hmS L.emitOp c).program 0
      ((compileMixedCode hmS L.emitOp (capMixedCode Lc Lf c)).assemble 0) ∧
    (compileMixedCode hmS L.emitOp c).program[
      0 + (compileMixedCode hmS L.emitOp (capMixedCode Lc Lf c)).size]? = some .halt := by
  rw [compileMixedCode_cap_eq, Nat.zero_add]
  exact ⟨⟨[], [.halt], rfl, rfl⟩, by simp [Code.program]⟩

private theorem setInLenCode_execPeak {rm : ResizeMode} {r_c w inFr inPadLen : ℕ}
    {z : Data Port (r_c + 6)} (hin : (z.addressSpaces .input).frontier = inFr + inPadLen)
    (hfit : 0 < inPadLen → Fits w (inFr + inPadLen)) :
    CodeExecPeak (σ := Sig rm) w (setInLenCode rm r_c inPadLen) z
      (fun u pk => u.addressSpaces = z.addressSpaces ∧
        (inPadLen ≠ 0 → u.regs (rInLen r_c) = inFr) ∧
        (∀ r, r ≠ rInLen r_c → r ≠ (wrapRegs r_c).rTmp → u.regs r = z.regs r) ∧
        ∀ p, pk p = (z.addressSpaces p).frontier)
      (if inPadLen = 0 then 0 else 3) := by
  simp only [setInLenCode]
  split_ifs with h0
  · exact .skip ⟨rfl, fun h => (h h0).elim, fun _ _ _ => rfl, fun _ => rfl⟩
  · have hf := hfit (Nat.pos_of_ne_zero h0)
    have hne : rInLen r_c ≠ (wrapRegs r_c).rTmp := Fin.ne_of_val_ne (by simp [rInLen, wrapRegs])
    let z₂ := (z.set (rInLen r_c) (inFr + inPadLen)).set (wrapRegs r_c).rTmp inPadLen
    have e₁ := CodeExecPeak.addressSpaceLen (σ := Sig rm) (B := .standard) (x := z)
      (d := rInLen r_c) (t := .input) (hin.symm ▸ hf)
    rw [hin] at e₁
    exact e₁.seq_eq_same (fun _ => le_rfl) <|
      (CodeExecPeak.const (by fits)).seq_eq_same (fun _ => le_rfl) <|
      .op (y := z₂.set (rInLen r_c) inFr) (by
        change (some (z₂.regs (rInLen r_c) - z₂.regs (wrapRegs r_c).rTmp)).bind
          (z₂.put w (rInLen r_c)) = _
        have hr : z₂.regs (rInLen r_c) - z₂.regs (wrapRegs r_c).rTmp = inFr := by
          simp [z₂, Data.set, hne]
        rw [hr, Option.bind_some]
        exact Data.put_eq_some.mpr ⟨by fits, rfl⟩)
        ⟨rfl, fun _ => by simp [Data.set],
          fun r h1 h2 => by simp [z₂, Data.set, h1, h2], fun _ => max_self _⟩

private theorem wrapInitPrologue_detReach {rm : ResizeMode}
    {qTab r_ds mScr w stateWidth outW Lc Lf loadT initFr outL : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    {loadParams : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr)}
    {initIn : WordRAM.AddressSpace} {inPad : List ℕ}
    {p : Program (Sig rm) .standard (r_ds + subAuxCount qTab mScr + 6)}
    (hp : Contains p 0 ((wrapInitPrologue B hmB loadParams inPad.length).assemble 0))
    (hsw : w ≤ stateWidth) (hw0 : B.w₀ ≤ w) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfitW : Fits w (1 + (initFr + (hdrW qTab + B.extraWords Lc Lf))))
    (hfit_in : 0 < inPad.length → Fits w (initIn.frontier + inPad.length))
    (hload : ∃ Lc', B.cap Lc' Lf = B.cap Lc Lf ∧
      LoadsInitParams w Lc' Lf loadT loadParams
        (callStore (zeroAddressSpace stateWidth
          (wrapInitFrontier rm (1 + tableLen rm B Lc Lf) initFr))
          (appendWords initIn inPad) outW outL)) :
    let r_c := r_ds + subAuxCount qTab mScr
    let len := tableLen rm B Lc Lf
    let st₂ := callStore (zeroAddressSpace stateWidth (wrapInitFrontier rm (1 + len) initFr))
      (appendWords initIn inPad) outW outL
    ∃ (tab : WordRAM.AddressSpace) (x₀ : Data Port (r_c + 6)) (k : ℕ),
      k ≤ wrapInitTime rm B mScr loadT inPad.length Lc Lf ∧
      tab.width = stateWidth ∧ tab.frontier = len ∧
      TableBankRep w (B.bank (hdrW qTab) w Lc Lf) tab ∧
      DetReach w p (threeAddressSpacePeak (1 + (initFr + (hdrW qTab + B.extraWords Lc Lf)))
        (appendWords initIn inPad).frontier outL)
        (.init st₂) ⟨(wrapInitPrologue B hmB loadParams inPad.length).size, x₀⟩ k ∧
      x₀.addressSpaces = callStore (concatBank tab (zeroAddressSpace stateWidth initFr))
        (appendWords initIn inPad) outW outL ∧
      x₀.regs (wrapRegs r_c).rOne = 1 ∧ x₀.regs (wrapRegs r_c).rLen = len ∧
      x₀.regs (wrapRegs r_c).rTail = 1 + len ∧ x₀.regs (rInBase r_c) = 0 ∧
      (inPad.length ≠ 0 → x₀.regs (rInLen r_c) = initIn.frontier) ∧
      ∀ c, x₀.regs ((wrapRegs r_c).regMap c) = 0 := by
  intro r_c len st₂
  let regs := wrapRegs r_c
  let pkB := initFr + (hdrW qTab + B.extraWords Lc Lf)
  let pkPre := threeAddressSpacePeak (1 + pkB) (appendWords initIn inPad).frontier outL
  have hlen_le : len ≤ hdrW qTab + B.extraWords Lc Lf := by
    cases rm <;> simp [len, tableLen, BankSpec.extraWords]
  obtain ⟨Lc', hcap, y, hy, has, hregs, hLc, hLf, hW, hleft⟩ := hload
  have ⟨hexE, hlenE, hbtE, hbankE⟩ : B.extraWords Lc' Lf = B.extraWords Lc Lf ∧
      tableLen rm B Lc' Lf = len ∧ buildTableTime rm B mScr Lc' Lf = buildTableTime rm B mScr Lc Lf
      ∧ B.bank (hdrW qTab) w Lc' Lf = B.bank (hdrW qTab) w Lc Lf := by
    cases rm <;> simp [len, BankSpec.extraWords, BankSpec.tableWords, BankSpec.scrWords,
      BankSpec.bank, BankSpec.tableOffset, BankSpec.buildTime, tableLen, buildTableTime,
      hcap, congrFun hcap]
  have hp23 := contains_seq_right hp
  obtain ⟨_, pk₁, k₁, hk₁, _, ⟨rfl, hpk₁⟩, hdr₁⟩ :=
    DetReach.of_codeExecPeak (hy.rename_eq (x := Data.init st₂) regs.regMap_inj) hp.append_left
  obtain ⟨tab, htw, htfr, htab, hbuild₀⟩ := buildTableCode_execPeak (Lc := Lc')
    (σ := fun _ : Unit => .readWrite rm) (tTab := ()) rfl (tabWidth := stateWidth)
    (initFr := initFr) B hmB
    (x₀ := ⟨y.regs, fun _ => ⟨stateWidth,
      if rm = .full then initFr else tableLen rm B Lc' Lf + initFr, fun _ => 0⟩⟩)
    hw0 hsw hprog (by cases rm <;> dsimp only <;> rw [hexE] <;> fits)
    hregs (by cases rm <;> rfl) hleft hLc hLf hW
  obtain ⟨z, k₂, hk₂, hdr₂, hz_st, hz_oth, hz1, hzL, hzT, hz_c, hz_keep⟩ :=
    concatInitPrefix_detReach (σ := Sig rm) (sw := stateWidth) (initFr := initFr) (pkPre := pkB)
      (pre := tab) ThreeAddressSpacePort.state rm le_rfl exactAdditiveSimStandard regs
      (subLcReg r_ds qTab mScr) hp23.append_left
      (Data.extend_regs_of_notMem y (Data.init st₂) (natAdd_notMem_castAdd r_c 2))
      (by
        rw [Data.extend_addressSpaces, has, htfr, hlenE]
        cases rm <;> rfl)
      ((show Fits w tab.frontier by fits).mono hsw) hfitW (by
        rw [show (y.extend regs.regMap (Data.init st₂)).regs ∘ regs.regMap = y.regs from
          funext (Data.extend_regs_apply regs.regMap_inj y _), htfr]
        refine hbuild₀.mono (fun _ _ ⟨hu, hpk⟩ => ?_) le_rfl
        subst hu
        exact ⟨by simp [Data.init, Data.set], rfl, ((hpk ()).trans (by simp [pkB, hexE])).le⟩)
  simp only [hlenE, hbankE, hbtE] at htfr htab hk₂
  have hz_as : z.addressSpaces = callStore (concatBank tab (zeroAddressSpace stateWidth initFr))
      (appendWords initIn inPad) outW outL := funext fun
    | .state => hz_st
    | .input => (hz_oth .input fun h => nomatch h).trans (congrFun has .input)
    | .output => (hz_oth .output fun h => nomatch h).trans (congrFun has .output)
  obtain ⟨x₀, pk₃, k₃, hk₃, _, ⟨hx_as, hx_in, hx_keep, hpk₃⟩, hdr₃⟩ :=
    DetReach.of_codeExecPeak (setInLenCode_execPeak (rm := rm) (inFr := initIn.frontier)
      (congrArg (fun s => (s .input).frontier) hz_as) hfit_in) (contains_seq_right hp23)
  have hcs {s : WordRAM.AddressSpace} (hs : s.frontier ≤ 1 + pkB) :
      ∀ q, (callStore s (appendWords initIn inPad) outW outL q).frontier ≤ pkPre q
    | .state => hs | .input | .output => le_rfl
  have hdr := ((hdr₁.mono_peak fun q => (hpk₁ q).le.trans <| hcs (by
        cases rm <;> dsimp only [zeroAddressSpace, wrapInitFrontier, tableLen,
          BankSpec.extraWords, pkB] <;> omega) q).trans
      (hdr₂.mono_peak fun q => by
        rw [Data.extend_addressSpaces, has]
        rcases q with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [pkPre, callStore, threeAddressSpaceStore,
          packDSStore, zeroAddressSpace, threeAddressSpacePeak])).trans
    (hdr₃.mono_peak fun q => (hpk₃ q).le.trans <| hz_as ▸ hcs (by
      simp only [concatBank_frontier, zeroAddressSpace, htfr, pkB]
      omega) q)
  have hne (i j : Fin 6) (h : i ≠ j) : Fin.natAdd r_c i ≠ Fin.natAdd r_c j :=
    fun he => h (Fin.natAdd_injective 6 r_c he)
  refine ⟨tab, x₀, k₁ + k₂ + k₃, Nat.add_le_add (Nat.add_le_add hk₁ hk₂) hk₃, htw, htfr, htab,
    by simpa only [wrapInitPrologue, r_c, pkPre, pkB, State.init, Cslib.Program.Code.size,
      Nat.zero_add, Nat.add_assoc] using hdr, hx_as.trans hz_as,
    (hx_keep _ (hne 0 5 (by decide)) (hne 0 3 (by decide))).trans hz1,
    (hx_keep _ (hne 1 5 (by decide)) (hne 1 3 (by decide))).trans (hzL.trans htfr),
    (hx_keep _ (hne 2 5 (by decide)) (hne 2 3 (by decide))).trans
      (hzT.trans (congrArg (1 + ·) htfr)),
    (hx_keep _ (hne 4 5 (by decide)) (hne 4 3 (by decide))).trans
      ((hz_keep _ (natAdd_notMem_castAdd r_c 4) (hne 4 0 (by decide)) (hne 4 1 (by decide))
        (hne 4 2 (by decide)) (hne 4 3 (by decide))).trans
        (Data.extend_regs_of_notMem y _ (natAdd_notMem_castAdd r_c 4))), hx_in,
    fun c => (hx_keep _ (fun h => natAdd_notMem_castAdd r_c 5 ⟨c, h⟩)
      (fun h => natAdd_notMem_castAdd r_c 3 ⟨c, h⟩)).trans (hz_c c)⟩

/-! ## Shared `DSSim` certificate -/

private theorem tableBank_init_sim {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr w stateWidth outW Lc Lf loadT initFr initPk initOutLen : ℕ}
    {loadParams : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr)}
    {inPad : List ℕ} {P : DSCode rm (F.toBasis .standard none none) r_ds}
    {initIn : WordRAM.AddressSpace}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (hsw : w ≤ stateWidth) (haw : max (aMax * Lf) w₀ ≤ w) (hw0 : L.B.w₀ ≤ w)
    (hprog : ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hfit_in : 0 < inPad.length → Fits w (initIn.frontier + inPad.length))
    (hload : ∃ Lc', L.B.cap Lc' Lf = L.B.cap Lc Lf ∧
      LoadsInitParams w Lc' Lf loadT loadParams
        (callStore (zeroAddressSpace stateWidth
          (wrapInitFrontier rm (1 + tableLen rm L.B Lc Lf) initFr))
          (appendWords initIn inPad) outW initOutLen))
    (hin_bd : initIn.Bounded) (hfr_le : initFr ≤ initPk)
    (hfit₂ : Fits w (wrapInitPeak rm (1 + tableLen rm L.B Lc Lf)
      (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk)) :
    let len := tableLen rm L.B Lc Lf
    let pk₂ := wrapInitPeak rm (1 + len) (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk
    let stateInv (st : WordRAM.AddressSpace) : Prop :=
      st.Bounded ∧ st.width = stateWidth ∧ HasConcatHeader len st ∧
        TableBankRep w (L.B.bank (hdrW qTab) w Lc Lf) (st.slice 1 len)
    ∃ W : WrappedSim w w (capDSCode Lc Lf P).initProg
        (wrapDSCode L hmB hmS loadParams inPad.length P).initProg
        (.init (callStore (zeroAddressSpace stateWidth initFr) initIn outW initOutLen))
        (.init (callStore (zeroAddressSpace stateWidth (wrapInitFrontier rm (1 + len) initFr))
          (appendWords initIn inPad) outW initOutLen)),
      W.sim.c ≤ 3 * tableStepFactor qTab nScr K₀ ∧
      W.cPre + W.sim.cHalt ≤ wrapInitTime rm L.B mScr loadT inPad.length Lc Lf + 1 ∧
      W.sim.q ≤ 0 ∧
      W.sim.peakOk (threeAddressSpacePeak initPk initIn.frontier initOutLen) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak initPk initIn.frontier initOutLen)) ≤
        threeAddressSpacePeak pk₂ (appendWords initIn inPad).frontier initOutLen ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        stateInv (fin₂ .state) ∧ dropBank (1 + len) (fin₂ .state) = fin₁ .state ∧
        fin₂ .output = fin₁ .output := by
  intro len pk₂ stateInv
  let r_c := r_ds + subAuxCount qTab mScr
  let ad := initAdapters rm r_c inPad.length
  let c := Code.seq (wrapInitPrologue L.B hmB loadParams inPad.length)
    ((adapterMacro ad (wrapRegs r_c).regMap).compileCode (compileMixedCode hmS L.emitOp P.initCode))
  let st₁ := callStore (zeroAddressSpace stateWidth initFr) initIn outW initOutLen
  have hp : 1 + (initFr + (hdrW qTab + L.B.extraWords Lc Lf)) ≤ pk₂ ∧ 1 + len + initPk ≤ pk₂ := by
    cases rm <;> dsimp only [pk₂, len, wrapInitPeak, tableLen] <;> omega
  have hp0 : Contains c.program 0 (c.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  obtain ⟨tab, x₀, k, hk, htw, htfr, htab, hdr, hx_as, h1, hL, hT, hB, hI, hc⟩ :=
    wrapInitPrologue_detReach L.B hmB hp0.append_left hsw hw0 hprog (hfit₂.of_le hp.1) hfit_in hload
  have hP := @initOther_props rm r_c inPad.length
  have hv : AdaptersValid ad (wrapRegs r_c).regMap x₀.regs := concatAdapters_valid _ _ _ _ _ _ _
    ((congrArg₂ (· + ·) h1 hL).trans hT.symm).le (fun i hi => (hP i hi).1)
    (fun i hi _ => (hP i hi).2.1 _) (fun i hi _ => (hP i hi).2.2.1 _)
  have ho {u} : (ad (some .output)).view u = u.addressSpaces .output := by
    simp [ad, concatAdapters, initOther, passthrough]
  let MS := adapterMacroSound ad (wrapRegs r_c).regMap x₀ w 3 (by decide)
    (concatAdapters_maxSteps _ _ _ _ _ _ _ fun i hi => (hP i hi).2.2.2.1) hv
    (fun pk => threeAddressSpacePeak (1 + len + pk (some .state))
      (x₀.addressSpaces .input).frontier (pk (some .output)))
    (fun _ _ h => fun | .state => Nat.add_le_add_left (h _) _ | .input => le_rfl | .output => h _)
    (fun hr => fun
      | .state => concatAdapters_host_frontier_le _ _ _ _ _ _ _ hT hv hr
      | .input => (congrArg (·.frontier) (hr.frame.untouched_addressSpaces .input fun
          | none, hw | some .input, hw => nomatch hw
          | some .state, _ => by simp [ad, concatAdapters, tailSlice]
          | some .output, _ => by simp [ad, concatAdapters, initOther, passthrough])).le
      | .output => (congrArg (·.frontier) (ho ▸ hr.views_eq (some .output))).le)
  obtain ⟨hp₂, hhalt₂⟩ := compileMixed_cap_contains_and_halt (Lc := Lc) (Lf := Lf) L hmS P.initCode
  let S₁₂ := (compileMixedCodeSubprogSim L hmS rfl rfl haw htab hp₂).compStrictRight
    (MS.toSubprogSim (Nat.zero_add _ ▸ contains_seq_right hp0) (fun _ _ => trivial)
      (fun _ _ _ => trivial)) rfl hhalt₂
  have hx_st : x₀.addressSpaces .state = tab.concatBank _ := congrFun hx_as .state
  have hx_in : x₀.addressSpaces .input = appendWords initIn inPad := congrFun hx_as .input
  have hx_bd := hx_st ▸ (bounded_zeroAddressSpace stateWidth initFr).concatBank
    (fun a ha => (htab.mem_fits a ha).mono hsw) ((show Fits w tab.frontier by fits).mono hsw)
  have hx_hdr := hx_st ▸ hasConcatHeader_concatBank tab (zeroAddressSpace stateWidth initFr)
  have hoth : ∀ i (hi : i ≠ .state), let a := initOther rm r_c inPad.length i hi
      a.view x₀ = st₁ i ∧ a.inv x₀ ∧ ∀ pk, a.headroom w x₀.regs pk
    | .state, h => (h rfl).elim | .output, _ => ⟨congrFun hx_as .output, trivial, fun _ => trivial⟩
    | .input, _ => if h0 : inPad.length = 0 then by
        simp [initOther, passthrough, hx_in, List.eq_nil_of_length_eq_zero h0,
          appendWords_nil hin_bd.2, st₁, callStore, threeAddressSpaceStore, packDSStore]
      else by
        simp only [initOther, h0, ↓reduceIte, fixedSlice, hx_in, r_c, hB, hI h0, Nat.zero_add,
          Nat.sub_zero, appendWords, WordRAM.AddressSpace.slice]
        exact ⟨WordRAM.AddressSpace.ext rfl (Nat.min_eq_left (by omega)) (funext fun a => by
            dsimp only
            split_ifs <;> first | rfl | exact (hin_bd.2 a (by omega)).symm | omega),
          Or.inr (Nat.le_add_right _ _),
          fun _ => Or.inr ((Nat.le_add_right _ _).trans (hfit_in (by omega)).le)⟩
  refine ⟨⟨subprogToStepSimHalt S₁₂
    (c.length_assemble 0 ▸ List.getElem?_concat_length : (c.assemble 0 ++ [.halt])[c.size]? = _)
    (fun f₁ f₂ => stateInv (f₂ .state) ∧ dropBank (1 + len) (f₂ .state) = f₁ .state ∧
      f₂ .output = f₁ .output) (by
      rintro _ _ ⟨_, h12, h23⟩
      obtain ⟨hh, hpre, _, htail⟩ := concatAdapters_host_exit _ _ _ _ _ _ _ h1 hL hT hv
        (fun i hi => (hP i hi).1) (htfr ▸ hx_hdr) h23
      let b := h23.frame.bounded .state hx_bd
      exact ⟨⟨b, (h23.frame.width_eq .state).trans (congrArg (·.width) hx_st), hh,
          (hpre.trans h12.tab_eq).symm ▸ htab⟩,
        (slice_eq_dropBank (1 + len) b.2).symm.trans (htail.trans (h12.port_eq .state)),
        (ho ▸ h23.views_eq (some .output)).trans (h12.port_eq .output)⟩),
      wrapInitTime rm L.B mScr loadT inPad.length Lc Lf, _,
      ⟨_, k, hk, hdr, ⟨0, Data.init (tableBankStore tab st₁)⟩,
        compileMixedCodeSubprogSim_rel_entry L hmS rfl rfl haw htab (TableBankRel.init w tab st₁),
        MS.blockRel_entry (concatAdapters_entry _ _ _ _ _ _ _ h1 hL hT (htfr ▸ hx_hdr).1 hc
          (hx_st ▸ htfr ▸ slice_concatBank_left htw htab.bounded.2)
          (by simpa [hx_st, htfr, tableBankStore, Data.init, concatBank_frontier, st₁, callStore,
            threeAddressSpaceStore, packDSStore] using slice_concatBank_right tab fun _ _ => rfl)
          (fun i hi => (hoth i hi).1) (fun i hi => (hoth i hi).2.1))⟩⟩,
    (Nat.mul_comm _ _).le, le_rfl, le_rfl,
    ⟨trivial, concatAdapters_headroom _ _ _ _ _ _ _ h1 hL hT (hfit₂.of_le hp.2)
      fun i hi => (hoth i hi).2.2 _⟩, sup_le (threeAddressSpacePeak_mono hp.1) (fun
      | .state => hp.2 | .input => (congrArg (·.frontier) hx_in).le | .output => le_rfl),
    fun _ _ h => h⟩

private theorem tableBank_op_sim {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr w stateWidth outW Lc Lf : ℕ}
    {loadParams : Code (Sig rm) .standard (r_ds + subAuxCount qTab mScr)}
    {inPadLen : ℕ} {P : DSCode rm (F.toBasis .standard none none) r_ds}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (haw : max (aMax * Lf) w₀ ≤ w)
    {st₂ inp₁ : WordRAM.AddressSpace} {outL₁ pk₁ : ℕ}
    (hinv : st₂.Bounded ∧ st₂.width = stateWidth ∧
      HasConcatHeader (tableLen rm L.B Lc Lf) st₂ ∧
      TableBankRep w (L.B.bank (hdrW qTab) w Lc Lf) (st₂.slice 1 (tableLen rm L.B Lc Lf)))
    (hfr_le : (dropBank (1 + tableLen rm L.B Lc Lf) st₂).frontier ≤ pk₁)
    (hfit₂ : Fits w (1 + tableLen rm L.B Lc Lf + pk₁)) :
    let len := tableLen rm L.B Lc Lf
    ∃ W : WrappedSim w w (capDSCode Lc Lf P).opProg
        (wrapDSCode L hmB hmS loadParams inPadLen P).opProg
        (.init (callStore (dropBank (1 + len) st₂) inp₁ outW outL₁))
        (.init (callStore st₂ inp₁ outW outL₁)),
      W.sim.c ≤ 3 * tableStepFactor qTab nScr K₀ ∧
      W.cPre + W.sim.cHalt ≤ 3 + 1 ∧
      W.sim.q ≤ 0 ∧
      W.sim.peakOk (threeAddressSpacePeak pk₁ inp₁.frontier outL₁) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak pk₁ inp₁.frontier outL₁)) ≤
        threeAddressSpacePeak (1 + len + pk₁) inp₁.frontier outL₁ ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        ((fin₂ .state).Bounded ∧ (fin₂ .state).width = stateWidth ∧
          HasConcatHeader len (fin₂ .state) ∧
          TableBankRep w (L.B.bank (hdrW qTab) w Lc Lf) ((fin₂ .state).slice 1 len)) ∧
        dropBank (1 + len) (fin₂ .state) = fin₁ .state ∧
        fin₂ .output = fin₁ .output := by
  intro len
  obtain ⟨hbd, hwid, hhdr, htab⟩ := hinv
  let tab := st₂.slice 1 len
  let st₁ := callStore (dropBank (1 + len) st₂) inp₁ outW outL₁
  let st₂S := callStore st₂ inp₁ outW outL₁
  obtain ⟨hp₂, hhalt₂⟩ := compileMixed_cap_contains_and_halt (Lc := Lc) (Lf := Lf) L hmS P.opCode
  let S₁ := compileMixedCodeSubprogSim L hmS rfl rfl haw htab hp₂
  let W₁ := (subprogToStepSimHalt S₁ hhalt₂ (fun f₁ f₂ => f₂ = tableBankStore tab f₁)
    fun h => h.addressSpaces_eq).toWrappedSim
      (compileMixedCodeSubprogSim_rel_entry (pc₂ := 0) L hmS rfl rfl haw htab
        (TableBankRel.init w tab st₁))
  let W₂ := concatCallCodeWrappedSim w len ThreeAddressSpacePort.state .readOnly (readOnly_le _)
    (readOnly_le _) exactAdditiveSimStandard (wrapRegs (r_ds + subAuxCount qTab mScr))
    (compileMixedCode hmS L.emitOp P.opCode) (st₁ := tableBankStore tab st₁) (st₂ := st₂S)
    hhdr (by fits) rfl (slice_eq_dropBank (1 + len) hbd.2)
    (fun i hi => by rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> first | exact (hi rfl).elim | rfl)
  have hok : W₂.sim.peakOk W₁.pkPre :=
    show Fits w (1 + len + (dropBank (1 + len) st₂).frontier) by fits
  refine ⟨W₁.compStrictRight W₂ rfl hok, (Nat.mul_comm _ _).le, le_rfl, le_rfl,
    ⟨trivial, hfit₂⟩, sup_le (sup_le ?_ ?_) ?_, ?_⟩
  · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · have := hhdr.1
      change st₂.frontier ≤ 1 + len + pk₁
      dsimp only [dropBank] at hfr_le
      omega
    · exact le_rfl
    · exact le_rfl
  · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact (ite_eq_left rfl).trans_le (Nat.add_le_add_left hfr_le (1 + len))
    · exact (ite_eq_right (fun h : ThreeAddressSpacePort.input = .state => nomatch h)).le
    · exact (ite_eq_right (fun h : ThreeAddressSpacePort.output = .state => nomatch h)).le
  · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩)
    · exact (ite_eq_left rfl).le
    · exact (ite_eq_right (fun h : ThreeAddressSpacePort.input = .state => nomatch h)).le
    · exact (ite_eq_right (fun h : ThreeAddressSpacePort.output = .state => nomatch h)).le
  · rintro _ _ ⟨_, rfl, hex⟩
    exact ⟨⟨hex.bounded .state hbd, (hex.width_eq .state).trans hwid, hex.header,
        (hex.prefix_preserved rfl).symm ▸ htab⟩,
      hex.dropBank_eq hbd, hex.other_eq .output (fun h => nomatch h)⟩

/-- Computable `DSSim` certificate simulating `capDSCode Lc Lf P` on
`wrapDSCode L hmB hmS loadParams inPad.length P` with zero retry probability (`qInit = qOp = 0`),
step dilation `3 * tableStepFactor qTab nScr K₀`, initialization overhead
`wrapInitTime rm L.B mScr loadT inPad.length Lc Lf`, and per-operation prologue overhead `3`.
Initialization-only hypotheses (`hsw`, `hw0`, `hprog`, `hfit_in`, `hload`) are guarded by
`initIn.Bounded`, `initFr ≤ initPk`, and `Fits w initPk₂`, and `hload` permits loading any `Lc'`
with `L.B.cap Lc' Lf = L.B.cap Lc Lf`. -/
@[expose] def tableBankDSSim {rm : ResizeMode} {F : MixedOpFamily}
    {qTab nScr K₀ aMax w₀ r_ds mScr w stateWidth outW Lc Lf loadT initFr initPk initOutLen : ℕ}
    {loadParams : Code (ThreeAddressSpaceSig (.readWrite rm)) .standard
      (r_ds + subAuxCount qTab mScr)}
    {inPad : List ℕ} {P : DSCode rm (F.toBasis .standard none none) r_ds}
    {initIn : WordRAM.AddressSpace}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hpad_bd : ∀ v ∈ inPad, Fits initIn.width v)
    (hsw : initIn.Bounded → initFr ≤ initPk →
      Fits w (wrapInitPeak rm (1 + tableLen rm L.B Lc Lf)
        (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk) → w ≤ stateWidth)
    (hw0 : initIn.Bounded → initFr ≤ initPk →
      Fits w (wrapInitPeak rm (1 + tableLen rm L.B Lc Lf)
        (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk) → L.B.w₀ ≤ w)
    (hprog : initIn.Bounded → initFr ≤ initPk →
      Fits w (wrapInitPeak rm (1 + tableLen rm L.B Lc Lf)
        (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk) →
      ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hfit_in : initIn.Bounded → initFr ≤ initPk →
      Fits w (wrapInitPeak rm (1 + tableLen rm L.B Lc Lf)
        (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk) →
      0 < inPad.length → Fits w (initIn.frontier + inPad.length))
    (hload : initIn.Bounded → initFr ≤ initPk →
      Fits w (wrapInitPeak rm (1 + tableLen rm L.B Lc Lf)
        (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk) →
      ∃ Lc', L.B.cap Lc' Lf = L.B.cap Lc Lf ∧
        LoadsInitParams w Lc' Lf loadT loadParams
          (callStore (zeroAddressSpace stateWidth
            (wrapInitFrontier rm (1 + tableLen rm L.B Lc Lf) initFr))
            (appendWords initIn inPad) outW initOutLen)) :
    DSSim w w stateWidth stateWidth outW outW
      (capDSCode Lc Lf P) (wrapDSCode L hmB hmS loadParams inPad.length P)
      initFr initPk initOutLen initIn where
  spaceMap n := 1 + tableLen rm L.B Lc Lf + n
  spaceMap_mono _ _ h := Nat.add_le_add_left h _
  initFr₂ := wrapInitFrontier rm (1 + tableLen rm L.B Lc Lf) initFr
  initPk₂ := wrapInitPeak rm (1 + tableLen rm L.B Lc Lf)
    (1 + (hdrW qTab + L.B.extraWords Lc Lf)) initFr initPk
  initIn₂ := appendWords initIn inPad
  initIn₂_bounded h := h.appendWords hpad_bd
  mapOpIn inp _ := inp
  mapOpIn_bounded h := h
  outLenMap := id
  decodeOut _ out := out
  stateInv st₂ := st₂.Bounded ∧ st₂.width = stateWidth ∧
    HasConcatHeader (tableLen rm L.B Lc Lf) st₂ ∧
    TableBankRep w (L.B.bank (hdrW qTab) w Lc Lf) (st₂.slice 1 (tableLen rm L.B Lc Lf))
  decodeState := dropBank (1 + tableLen rm L.B Lc Lf)
  state_bounded := fun ⟨hb, hw, _⟩ _ _ => ⟨hb, hw⟩
  state_frontier_le := fun ⟨_, _, hhdr, _⟩ => (Nat.add_sub_cancel' hhdr.1).ge
  cInit := 3 * tableStepFactor qTab nScr K₀
  ovInit := wrapInitTime rm L.B mScr loadT inPad.length Lc Lf
  qInit := 0
  qInit_lt_one := zero_lt_one
  cOp := 3 * tableStepFactor qTab nScr K₀
  ovOp := 3
  qOp := 0
  qOp_lt_one := zero_lt_one
  opCallOk _ _ _ _ := True
  init_sim hin_bd hfr_le hfit₂ _ := by
    exact tableBank_init_sim L hmB hmS (hsw hin_bd hfr_le hfit₂) haw (hw0 hin_bd hfr_le hfit₂)
      (hprog hin_bd hfr_le hfit₂) (hfit_in hin_bd hfr_le hfit₂) (hload hin_bd hfr_le hfit₂)
      hin_bd hfr_le hfit₂
  op_sim hinv _ _ hfr_le _ _ hfit₂ _ := by
    exact tableBank_op_sim L hmB hmS haw hinv hfr_le hfit₂

/-! ## Mixed `(Lc, Lf)` elimination theorems -/

/-- Package `exists_mixed_lower` with `wrap_overhead_bounds` for the 8-step (or 6-step when no
sub-table is compatible) `loadInitParamsCode` prefix and 3-word `[Lc, Lf, w]` `.input` suffix in
resize mode `rm`. -/
theorem exists_mixed_ctx (rm : ResizeMode) (F : MixedOpFamily) {ε : ℝ} (hε : 0 < ε) :
    ∃ (qTab nScr K₀ aMax cMax w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ aMax w₀)
      (mScr C_bd wMin : ℕ) (_ : L.B.buildScr ≤ mScr) (_ : nScr ≤ mScr),
      (∀ Lc Lf, 1 + tableLen rm L.B Lc Lf ≤ 1 + (hdrW qTab + L.B.extraWords Lc Lf) ∧
        ((1 + (hdrW qTab + L.B.extraWords Lc Lf) : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((wrapInitTime rm L.B mScr (if decide (∃ t, L.B.isCompat t = true) then 8 else 6) 3
            Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lf : ℕ}, max (aMax * Lf) wMin ≤ w →
        max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧
          (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Lf ≤ w := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C₀, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_lower F hε 0
  refine ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr,
    27 * C₀ + 21 * hdrW qTab + 60 + 8, wMin, hmB, hmS, fun Lc Lf => ?_, hpar⟩
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf) :=
    le_add_of_le_of_nonneg (one_le_pow₀ (by norm_num)) (by positivity)
  obtain ⟨hex, htm⟩ :=
    wrap_overhead_bounds (rm := rm) (mScr := mScr) (C₀ := C₀) (loadT := 8) (inPadLen := 3)
      (Lc := Lc) (Lf := Lf) L.B hX (by simpa only [Nat.add_zero] using (hbd Lc Lf).2.2)
  exact ⟨by cases rm <;> simp [tableLen, BankSpec.extraWords], hex,
    (Nat.cast_le.mpr (by
      cases decide (∃ t, L.B.isCompat t = true) <;>
        simp only [reduceCtorEq, ↓reduceIte, wrapInitTime] <;> omega)).trans htm⟩

/-- Build the `LoadsInitParams` witness for `loadInitParamsCode` on a trailing `[Lc, Lf, w]` suffix
without assuming `Fits w Lc`: when some sub-table is compatible, `Fits w Lc` follows from `hfit₂`,
and otherwise `loadLc = false` leaves `subLcReg = 0` with identical `B.cap` entries. -/
theorem mixed_loads_init_params {rm : ResizeMode}
    {qTab r_ds mScr w stateWidth outW Lc Lf initFr initPk outL : ℕ} (B : BankSpec qTab)
    {initIn : WordRAM.AddressSpace}
    (hLf_le : Lf ≤ w) (hfit_in : Fits w (initIn.frontier + 3))
    (hfit₂ : Fits w (wrapInitPeak rm (1 + tableLen rm B Lc Lf)
      (1 + (hdrW qTab + B.extraWords Lc Lf)) initFr initPk)) :
    let loadLc := decide (∃ t : Fin qTab, B.isCompat t = true)
    ∃ Lc', B.cap Lc' Lf = B.cap Lc Lf ∧
      LoadsInitParams (rm := rm) w Lc' Lf (if loadLc then 8 else 6)
        (loadInitParamsCode (σ := ThreeAddressSpaceSig (.readWrite rm))
          ThreeAddressSpacePort.input r_ds qTab mScr loadLc)
        (callStore (zeroAddressSpace stateWidth
          (wrapInitFrontier rm (1 + tableLen rm B Lc Lf) initFr))
          (appendWords initIn [Lc, Lf, w]) outW outL) := by
  intro loadLc
  refine ⟨if loadLc then Lc else 0, funext fun t => ?_,
    loadInitParamsCode_execPeak (loadLc := loadLc) rfl hfit_in (fun hc => ?_)
      ((fits_self w).of_le hLf_le)⟩
  · by_cases hc : ∃ s : Fin qTab, B.isCompat s = true
    · simp [loadLc, hc]
    · simp [BankSpec.cap, Bool.eq_false_iff.mpr fun ht => hc ⟨t, ht⟩]
  · obtain ⟨t, ht⟩ := of_decide_eq_true hc
    have htab := B.tableOffset_add_le Lc Lf t
    simp only [BankSpec.cap, ht, ↓reduceIte] at htab
    have hlt : Lc < 2 ^ (Lc + 1) := (Nat.lt_succ_self Lc).trans Nat.lt_two_pow_self
    cases rm <;> dsimp only [wrapInitPeak, tableLen, BankSpec.extraWords] at hfit₂ <;> fits

/-- Every entry of the trailing parameter triple `[Lc, Lf, w]` fits in `wid` bits when `Lf ≤ w` and
both `Lc` and `w` fit in `wid` bits. -/
theorem initParams_triple_fits {w wid Lc Lf : ℕ}
    (hLf_le : Lf ≤ w) (hLc_in : Fits wid Lc) (hw_in : Fits wid w) :
    ∀ v ∈ [Lc, Lf, w], Fits wid v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact hLc_in
  · exact hw_in.of_le hLf_le
  · exact hw_in

/-- **Deterministic three-address-space Four-Russians elimination.** Compiles a uniform `DSCode`
over `F.toBasis .standard none none` in either resize mode `rm` (`.fixed` or `.full`) into plain
`Basis.standard` with `rAux` extra registers, building lookup tables once at the front of `.state`
from the trailing `[Lc, Lf, w]` words appended to `C.initInput`. Each operation incurs the 3-step
header-loading prologue (`C'.charge s o = K * C.charge s o + 3`). Requires
`Fits C.initInput.width Lc` and `Fits C.initInput.width w`, plus `w ≤ stateWidth` and
`Fits w (C.initInput.frontier + 3)` whenever `Fits w (wrapInitPeak ...)` holds. Does not require
`Fits w Lc`, and the `(extra, build)` bounds hold independently of `Fits`. -/
theorem elimMixed_stateTransition (F : MixedOpFamily) {rm : ResizeMode} {r_ds : ℕ}
    (P : DSCode rm (F.toBasis .standard none none) r_ds) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd : ℕ) (len extra build : ℕ → ℕ → ℕ)
      (P' : DSCode rm .standard (r_ds + rAux)),
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.opCode.ReadsWidth → ¬P'.opCode.ReadsWidth) ∧
      (∀ Lc Lf, len Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w stateWidth Lc Lf : ℕ} {s₀ : D.State}
        (C : WordRAM.AddressSpace.StateTransitionImpl (capDSCode Lc Lf P) D w stateWidth s₀),
        (Fits w (wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak) →
          w ≤ stateWidth) →
        max (aMax * Lf) wMin ≤ w →
        Fits C.initInput.width Lc → Fits C.initInput.width w →
        (Fits w (wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak) →
          Fits w (C.initInput.frontier + 3)) →
        ∃ C' : WordRAM.AddressSpace.StateTransitionImpl P' D w stateWidth s₀,
          (∀ s, C'.spaceBound s = len Lc Lf + C.spaceBound s) ∧
          (∀ s o, C'.peakSpaceBound s o = len Lc Lf + C.peakSpaceBound s o) ∧
          C'.initFrontier = wrapInitFrontier rm (len Lc Lf) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak ∧
          C'.initTime ≤ K * C.initTime + build Lc Lf ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o + 3) ∧
          C'.outWidth = C.outWidth ∧
          C'.initInput = appendWords C.initInput [Lc, Lf, w] ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp ∧
          ∀ st, C'.potential st = K * C.potential (dropBank (len Lc Lf) st) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, _, L, mScr, C_bd, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_ctx rm F hε
  let loadLc := decide (∃ t, L.B.isCompat t = true)
  refine ⟨subAuxCount qTab mScr + 6, aMax, cMax, wMin, 3 * tableStepFactor qTab nScr K₀, C_bd,
    fun Lc Lf => 1 + tableLen rm L.B Lc Lf,
    fun Lc Lf => 1 + (hdrW qTab + L.B.extraWords Lc Lf),
    wrapInitTime rm L.B mScr (if loadLc then 8 else 6) 3,
    wrapDSCode L hmB hmS (loadInitParamsCode .input r_ds qTab mScr loadLc) 3 P,
    wrapDSCode_init_not_readsWidth L hmB hmS 3
      (loadInitParamsCode_not_readsWidth ThreeAddressSpacePort.input r_ds qTab mScr loadLc),
    wrapDSCode_op_not_readsWidth L hmB hmS _ 3, hbd,
    fun C hsw haw' hLc_in hw_in hfit_in => ?_⟩
  obtain ⟨haw, hw0, hprog, hLf_le⟩ := hpar haw'
  exact ⟨DSSim.liftDet C
      (tableBankDSSim (inPad := [_, _, _]) (loadT := if loadLc then 8 else 6) L hmB hmS haw
        (initParams_triple_fits hLf_le hLc_in hw_in)
        (fun _ _ hf => hsw hf) (fun _ _ _ => hw0) (fun _ _ _ => hprog)
        (fun _ _ hf _ => hfit_in hf)
        (fun _ _ hf => mixed_loads_init_params L.B hLf_le (hfit_in hf) hf))
      (fun h => by cases rm <;> dsimp only [tableBankDSSim, wrapInitPeak] at h <;> fits)
      (fun _ _ _ _ _ h => ⟨h.of_le (Nat.le_add_left _ _), trivial⟩),
    fun _ => rfl, fun _ _ => rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- **Randomized three-address-space Four-Russians elimination.** Compiles a uniform `DSCode` over
`F.toBasis .standard none none` in either resize mode `rm` (`.fixed` or `.full`) into plain
`Basis.standard`, preserving `Seed`, state-indexed `seedLaw`, `seedSlack`, and `singleState` while
building lookup tables once at the front of `.state` from the trailing `[Lc, Lf, w]` words appended
to `C.initInput`. Each operation incurs the 3-step header-loading prologue
(`C'.charge s o = K * C.charge s o + 3`). Requires `Fits C.initInput.width Lc` and
`Fits C.initInput.width w`, plus `w ≤ stateWidth` and `Fits w (C.initInput.frontier + 3)` whenever
`Fits w (wrapInitPeak ...)` holds. Does not require `Fits w Lc`. The `initTime` bound holds across
all of `ℝ≥0∞` (including `⊤`), and the `(extra, build)` bounds hold independently of `Fits`. -/
theorem elimMixed_randStateTransition (F : MixedOpFamily) {rm : ResizeMode} {r_ds : ℕ}
    (P : DSCode rm (F.toBasis .standard none none) r_ds) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd : ℕ) (len extra build : ℕ → ℕ → ℕ)
      (P' : DSCode rm .standard (r_ds + rAux)),
      (¬P.initCode.ReadsWidth → ¬P'.initCode.ReadsWidth) ∧
      (¬P.opCode.ReadsWidth → ¬P'.opCode.ReadsWidth) ∧
      (∀ Lc Lf, len Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w stateWidth Lc Lf : ℕ} {s₀ : D.State}
        (C : Randomized.StateTransitionImpl (capDSCode Lc Lf P) D w stateWidth s₀),
        (Fits w (wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak) →
          w ≤ stateWidth) →
        max (aMax * Lf) wMin ≤ w →
        Fits C.initInput.width Lc → Fits C.initInput.width w →
        (Fits w (wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak) →
          Fits w (C.initInput.frontier + 3)) →
        ∃ C' : Randomized.StateTransitionImpl P' D w stateWidth s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧
          C'.seedSlack = C.seedSlack ∧ C'.singleState = C.singleState ∧
          (∀ s, C'.spaceBound s = len Lc Lf + C.spaceBound s) ∧
          (∀ s o, C'.peakSpaceBound s o = len Lc Lf + C.peakSpaceBound s o) ∧
          C'.initFrontier = wrapInitFrontier rm (len Lc Lf) C.initFrontier ∧
          C'.initPeak = wrapInitPeak rm (len Lc Lf) (extra Lc Lf) C.initFrontier C.initPeak ∧
          C'.initTime ≤ (K : ℝ≥0∞) * C.initTime + (build Lc Lf : ℝ≥0∞) ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o + 3) ∧
          C'.outWidth = C.outWidth ∧
          C'.initInput = appendWords C.initInput [Lc, Lf, w] ∧
          C'.initOutLen = C.initOutLen ∧
          C'.encodeOp = C.encodeOp ∧ C'.outLen = C.outLen ∧ C'.decodeOp = C.decodeOp ∧
          HEq C'.potential (fun θ st => K * C.potential θ (dropBank (len Lc Lf) st)) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, _, L, mScr, C_bd, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_ctx rm F hε
  let K := 3 * tableStepFactor qTab nScr K₀
  let loadLc := decide (∃ t, L.B.isCompat t = true)
  refine ⟨subAuxCount qTab mScr + 6, aMax, cMax, wMin, K, C_bd,
    fun Lc Lf => 1 + tableLen rm L.B Lc Lf,
    fun Lc Lf => 1 + (hdrW qTab + L.B.extraWords Lc Lf),
    wrapInitTime rm L.B mScr (if loadLc then 8 else 6) 3,
    wrapDSCode L hmB hmS (loadInitParamsCode .input r_ds qTab mScr loadLc) 3 P,
    wrapDSCode_init_not_readsWidth L hmB hmS 3
      (loadInitParamsCode_not_readsWidth ThreeAddressSpacePort.input r_ds qTab mScr loadLc),
    wrapDSCode_op_not_readsWidth L hmB hmS _ 3, hbd,
    fun C hsw haw' hLc_in hw_in hfit_in => ?_⟩
  obtain ⟨haw, hw0, hprog, hLf_le⟩ := hpar haw'
  exact ⟨DSSim.liftRand C
      (tableBankDSSim (inPad := [_, _, _]) (loadT := if loadLc then 8 else 6) L hmB hmS haw
        (initParams_triple_fits hLf_le hLc_in hw_in)
        (fun _ _ hf => hsw hf) (fun _ _ _ => hw0) (fun _ _ _ => hprog)
        (fun _ _ hf _ => hfit_in hf)
        (fun _ _ hf => mixed_loads_init_params L.B hLf_le (hfit_in hf) hf))
      (K : ℝ≥0∞) K (by simp [tableBankDSSim, K]) (by simp [tableBankDSSim, K])
      (fun h => by cases rm <;> dsimp only [tableBankDSSim, wrapInitPeak] at h <;> fits)
      (fun _ _ _ _ _ _ h _ => ⟨h.of_le (Nat.le_add_left _ _), fun _ _ => trivial⟩),
    rfl, HEq.rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, le_rfl, rfl, fun _ _ => rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩

end Cslib.DataStructure.WordRAM.FourRussians.AddressSpace

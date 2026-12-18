/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Randomized
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.WordSize

/-!
# Randomized word-size adjustment for three-address-space data structures

This module lifts randomized three-address-space word-RAM data-structure certificates
(`Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl` and
`Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequenceImpl`) running at uniform CPU
and port width `w₁` over `wordBasis isExact` (either `Basis.exact` or `Basis.standard`) to uniform
exact-basis certificates running at target CPU and port width `w₂`, with `3 ≤ w₂` (implied by the
`4`-word initialization header fit), and with `w₁ ≤ C * w₂` and `Fits w₂ w₁` whenever `w₂ < w₁`.
Compose with `.toStandard` to target `Basis.standard`.

A single computable `DSCode` (`adjustRandDSCode isExact C a P`) instantiates `adjustDSCodeWith` at
capacity `oversampleCap C a`, dispatching at runtime on `w₂ < w₁` between `compileMultiRand` (for
any oversampling parameter `a : ℕ`) and `compileSingle`, independent of `w₁`, `w₂`, and the
certificate. In both resize modes the adjusted `initFrontier` is
`packedWords cert.initFrontier w₁ w₂` (preserving `initFrontier = 0` for empty-start `.full`
certificates). When `rm = .full`, `initCode` first grows one zero-initialized `.state` cell (`2`
steps, accounted for in `adjustCallOverhead .full true`), while `initPeak`, `spaceBound`, and
`peakSpaceBound` include `stateBase rm`.

Instantiating `adjustDSSimWith` with `compileMultiRandSubprogSim` yields one shared `DSSim`
certificate (`adjustRandDSSim`) carrying per-step bound `asSingleStepFactor` and
retry bound `0` when `w₁ ≤ w₂`, and per-step bound `asMultiRandStepFactor C a (asMaxConstBits ·)`
and retry-probability bound `asMultiRandRetryProb a w₂` when `w₂ < w₁`. Because
`asMultiRandRetryProb a w₂ ≤ 1 / 2`, the expected per-source-step dilation `c / (1 - q)` is bounded
above by the computable integer `adjustRandStepFactor`. Applying `DSSim.liftRand` and
`DSSim.liftObliv` then produces `adjustRandStateTransition` and `adjustObliviousSequence` for all
expected times in `ℝ≥0∞` (including `⊤`), with lossless transfer of full-width `w₁`-bit inputs and
outputs.

The simulation witness `adjustRandDSSim` and both certificate reductions are `noncomputable` because
their retry-probability and `initTime` fields use `ℝ≥0∞` operations. The compiled program
`adjustRandDSCode` and step-factor upper bound `adjustRandStepFactor` are computable. This module is
original library infrastructure and does not formalize a cited theorem.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustRandStepFactor`: computable upper bound
  on the expected per-source-step instruction dilation of `adjustRandDSCode`.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustRandDSCode`: computable uniform
  word-size-adjusted randomized `DSCode` dispatching at runtime between `compileMultiRand` and
  `compileSingle`.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustRandDSSim`: `DSSim` certificate backing
  `adjustRandDSCode` with retry-probability bound `0` when `w₁ ≤ w₂` and
  `asMultiRandRetryProb a w₂` when `w₂ < w₁`.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustRandStateTransition`:
  universe-polymorphic `Randomized.StateTransitionImpl` reduction from width `w₁` to width `w₂` via
  `adjustRandDSSim` and `DSSim.liftRand`, parametric in `rm : ResizeMode`, `isExact : Bool`, `C`,
  and `a`.
* `Cslib.DataStructure.WordRAM.AddressSpace.WordSize.adjustObliviousSequence`:
  universe-polymorphic `Randomized.ObliviousSequenceImpl` reduction from width `w₁` to width `w₂`
  via `adjustRandDSSim` and `DSSim.liftObliv`, parametric in `rm : ResizeMode`, `isExact : Bool`,
  `C`, and `a`.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.WordSize

open scoped ENNReal
open Cslib.WordRAM (AddressSpaceStore Fits ResizeMode)
open Cslib.WordRAM.AddressSpace
open Cslib.WordRAM.WordSize
open Cslib.WordRAM.WordSize.AddressSpace
open Cslib.DataStructure (ObliviousSequenceSpec StateTransitionSpec)
open Cslib.DataStructure.SeedCoupled (LatentState SeqOutcome)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized (CodeExecStore ObliviousPeakFits
  latentStatePort)

universe u v z

/-! ## Step-factor bound and uniform randomized wrapper -/

/-- Computable upper bound on the expected per-source-step instruction dilation of
`adjustRandDSCode`: `asSingleStepFactor` when `w₁ ≤ w₂`, and `2 * asMultiRandStepFactor C a maxBits`
when `w₂ < w₁` (using `asMultiRandRetryProb a w₂ ≤ 1 / 2` to bound `1 / (1 - q) ≤ 2`). -/
@[expose] def adjustRandStepFactor (C a w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then asSingleStepFactor else 2 * asMultiRandStepFactor C a maxBits

/-- Randomized specialization of `adjustDSCodeWith` using `compileMultiRand` at capacity
`oversampleCap C a` (`3 * oversampleCap C a` limbs per source register). Independent of `w₁`, `w₂`,
and any implementation certificate. -/
@[expose] def adjustRandDSCode (isExact : Bool) (C a : ℕ) {rm : ResizeMode} {r : ℕ}
    (P : DSCode rm (wordBasis isExact) r) :
    DSCode rm .exact (adjustRegs r (oversampleCap C a)) :=
  adjustDSCodeWith isExact (oversampleCap C a)
    (fun readState => compileMultiRand isExact C a portIdx (callBase rm readState)) P

/-! ## Shared `DSSim` certificate -/

private theorem randRetryProb_lt_one (a w₁ w₂ : ℕ) :
    (if w₁ ≤ w₂ then (0 : ℝ≥0∞) else asMultiRandRetryProb a w₂) < 1 := by
  split_ifs
  · exact zero_lt_one
  · exact asMultiRandRetryProb_lt_one a w₂

private theorem div_one_sub_le_adjustRandStepFactor (C a w₁ w₂ maxBits : ℕ) :
    ((if w₁ ≤ w₂ then asSingleStepFactor else asMultiRandStepFactor C a maxBits : ℕ) : ℝ≥0∞) /
      (1 - if w₁ ≤ w₂ then 0 else asMultiRandRetryProb a w₂) ≤
      (adjustRandStepFactor C a w₁ w₂ maxBits : ℝ≥0∞) := by
  unfold adjustRandStepFactor
  split_ifs
  · simp
  · have hq : asMultiRandRetryProb a w₂ ≤ (2 : ℝ≥0∞)⁻¹ :=
      (min_le_left _ _).trans_eq (one_div _)
    have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ 1 - asMultiRandRetryProb a w₂ :=
      ENNReal.one_sub_inv_two ▸ tsub_le_tsub_left hq 1
    calc (asMultiRandStepFactor C a maxBits : ℝ≥0∞) / (1 - asMultiRandRetryProb a w₂)
        ≤ (asMultiRandStepFactor C a maxBits : ℝ≥0∞) / 2⁻¹ :=
          ENNReal.div_le_div_left hhalf _
      _ = ((2 * asMultiRandStepFactor C a maxBits : ℕ) : ℝ≥0∞) := by
          rw [div_eq_mul_inv, inv_inv, mul_comm, Nat.cast_mul, Nat.cast_ofNat]

private theorem compileMultiRand_armSim {isExact : Bool} {rm : ResizeMode} {readState : Bool}
    {C a r w₁ w₂ n : ℕ}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) (wordBasis isExact) r}
    {src : AddressSpaceStore ThreeAddressSpacePort}
    (hfit : PackedPortFits (inputBase true) w₁ w₂ n) (hC : w₁ ≤ C * w₂) (hlt : w₂ < w₁) :
    MultiArmSim readState w₁ w₂ c
      (compileMultiRand isExact C a portIdx (callBase rm readState) c)
      src (asMultiRandStepFactor C a (asMaxConstBits c))
      (if w₁ ≤ w₂ then 0 else asMultiRandRetryProb a w₂) :=
  (ite_eq_right (Nat.not_le.mpr hlt)).symm ▸ fun hdrOf {_ _} hp {_} hu =>
    ⟨compileMultiRandSubprogSim portIdx_injective (callBase rm readState) hdrOf (fun _ => 0)
        (Nat.le_of_lt (two_lt_of_initIn_fit hfit)) hC hp,
      le_rfl, le_rfl, rfl, fun _ => id, fun _ _ => le_rfl, fun _ _ => id,
      CodeMacro.Sound.blockRel_entry _ hu⟩

/-- Randomized specialization of `adjustDSSimWith` via `compileMultiRandSubprogSim` (backing
`adjustRandDSCode isExact C a P`), with per-step bounds `asSingleStepFactor` (when `w₁ ≤ w₂`) or
`asMultiRandStepFactor C a (asMaxConstBits ·)` (when `w₂ < w₁`), retry-probability bounds
`qInit = qOp = if w₁ ≤ w₂ then 0 else asMultiRandRetryProb a w₂`, and no extra fourth conjunct in
`opCallOk`. Both `hinitIn_width` and `hinitOut_fit` carry all four `DSSim.init_sim` guards. -/
@[expose] noncomputable def adjustRandDSSim {isExact : Bool} {rm : ResizeMode}
    {C a r w₁ w₂ : ℕ}
    (P : DSCode rm (wordBasis isExact) r)
    (outW₁ initFr₁ initPk₁ initOutLen₁ : ℕ) (initIn₁ : Cslib.WordRAM.AddressSpace)
    (hC : w₂ < w₁ → w₁ ≤ C * w₂)
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : initIn₁.Bounded → initFr₁ ≤ initPk₁ →
      Fits w₂ (stateBase rm + packedWords initPk₁ w₁ w₂) → Fits w₁ initPk₁ →
      initIn₁.width = w₁)
    (hout_width : outW₁ = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ initIn₁.frontier)
    (hinitOut_fit : initIn₁.Bounded → initFr₁ ≤ initPk₁ →
      Fits w₂ (stateBase rm + packedWords initPk₁ w₁ w₂) → Fits w₁ initPk₁ →
      PackedPortFits 0 w₁ w₂ initOutLen₁) :
    DSSim w₁ w₂ w₁ w₂ outW₁ w₂ P (adjustRandDSCode isExact C a P)
      initFr₁ initPk₁ initOutLen₁ initIn₁ :=
  adjustDSSimWith (fun readState => compileMultiRand isExact C a portIdx (callBase rm readState))
    P outW₁ initFr₁ initPk₁ initOutLen₁ initIn₁
    (asMultiRandStepFactor C a (asMaxConstBits P.initCode))
    (asMultiRandStepFactor C a (asMaxConstBits P.opCode))
    (if w₁ ≤ w₂ then 0 else asMultiRandRetryProb a w₂)
    (if w₁ ≤ w₂ then 0 else asMultiRandRetryProb a w₂)
    (by exact randRetryProb_lt_one a w₁ w₂)
    (by exact randRetryProb_lt_one a w₁ w₂)
    none hw₁_fit hinitIn_width hout_width hinitIn_fit hinitOut_fit
    (fun hlt _ _ _ _ => by exact compileMultiRand_armSim hinitIn_fit (hC hlt) hlt)
    (fun hlt _ _ _ _ _ _ _ _ _ => by exact compileMultiRand_armSim hinitIn_fit (hC hlt) hlt)

/-! ## Randomized certificate reductions -/

/-- Lift a randomized seed-coupled three-address-space `Randomized.StateTransitionImpl` at uniform
width `w₁` over `wordBasis isExact` to width `w₂` over `Basis.exact` using the uniform compiled pair
`adjustRandDSCode isExact C a P`, via `adjustRandDSSim` and `DSSim.liftRand`, parametric in
`rm : ResizeMode`, `isExact : Bool`, `C`, and oversampling parameter `a : ℕ`.

Preserves `Seed`, `seedLaw`, `seedSlack`, and `singleState`, scales `initTime`, `initPotential`,
`potential`, and `charge` by `adjustRandStepFactor` (plus `adjustCallOverhead rm true` for
`initTime` and `adjustCallOverhead rm (opReadState rm)` for `charge`), and holds for all expected
times in `ℝ≥0∞` (including `⊤`). The lifted representation invariant pairs
`PackedStateInv rm w₁ w₂ cert.initFrontier st'` with
`cert.rep θ s (unpackState rm w₁ w₂ cert.initFrontier st')`. The `4`-word initialization header
requirement `hinitIn_fit` implies `3 ≤ w₂`, and `cert.initFrontier` is arbitrary. In both modes
`initFrontier` is `packedWords cert.initFrontier w₁ w₂` (preserving `initFrontier = 0` when
`cert.initFrontier = 0`). On `.full`, `initCode` grows one zero-initialized `.state` cell, while
`initPeak`, `spaceBound`, and `peakSpaceBound` include `stateBase rm`. Both `hC` and `hw₁_fit` are
guarded by `w₂ < w₁`; `hinitIn_width`, `hinitOut_fit`, and `hfit₀_w₁` are guarded by the packed
target initialization peak fit; and `hop_ok` and `hpeak_w₁` forward the full `DSSim.liftRand`
guards (representation, validity, packed target peak fit, single-state seed support, plus resting
frontier and `CodeExecStore` execution witness on `hop_ok`). -/
@[expose] noncomputable def adjustRandStateTransition {isExact : Bool} {rm : ResizeMode}
    {C a r w₁ w₂ : ℕ} {P : DSCode rm (wordBasis isExact) r}
    {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (cert : Randomized.StateTransitionImpl P D w₁ w₁ s₀)
    (hC : w₂ < w₁ → w₁ ≤ C * w₂)
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      cert.initInput.width = w₁)
    (hout_width : cert.outWidth = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ cert.initInput.frontier)
    (hinitOut_fit : Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      PackedPortFits 0 w₁ w₂ cert.initOutLen)
    (hfit₀_w₁ : w₁ < w₂ → Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      Fits w₁ cert.initPeak)
    (hop_ok : ∀ {θ s st} (o : D.Op), cert.rep θ s st → D.valid s o →
      Fits w₂ (stateBase rm + packedWords (cert.peakSpaceBound s o) w₁ w₂) →
      (cert.singleState → 0 < cert.seedSlack * cert.seedLaw s θ) →
      st.frontier ≤ cert.peakSpaceBound s o →
      (∃ (T : ℝ≥0∞) (μ : PMF (AddressSpaceStore ThreeAddressSpacePort)),
        CodeExecStore w₁ P.opCode
          (callStore st (cert.encodeOp o) cert.outWidth (cert.outLen o))
          (threeAddressSpacePeak (cert.peakSpaceBound s o) (cert.encodeOp o).frontier
            (cert.outLen o)) T μ) →
      (cert.encodeOp o).width = w₁ ∧
        PackedPortFits (inputBase (opReadState rm)) w₁ w₂ (cert.encodeOp o).frontier ∧
        PackedPortFits 0 w₁ w₂ (cert.outLen o))
    (hpeak_w₁ : w₁ < w₂ → ∀ {θ s st} (o : D.Op), cert.rep θ s st → D.valid s o →
      Fits w₂ (stateBase rm + packedWords (cert.peakSpaceBound s o) w₁ w₂) →
      (cert.singleState → 0 < cert.seedSlack * cert.seedLaw s θ) →
      Fits w₁ (cert.peakSpaceBound s o)) :
    Randomized.StateTransitionImpl (adjustRandDSCode isExact C a P) D w₂ w₂ s₀ :=
  (adjustRandDSSim P cert.outWidth cert.initFrontier cert.initPeak cert.initOutLen cert.initInput
    hC hw₁_fit (fun _ _ hfit₂ _ => hinitIn_width hfit₂) hout_width hinitIn_fit
    (fun _ _ hfit₂ _ => hinitOut_fit hfit₂)).liftRand cert
    (adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.initCode))
    (adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.opCode))
    (by exact div_one_sub_le_adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.initCode))
    (by exact div_one_sub_le_adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.opCode))
    (fun hfit₀ => (fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
      hfit₀ (fun hlt => hfit₀_w₁ hlt hfit₀)).1)
    (fun _ _ _ o hrep hv hfit hseed =>
      ⟨(fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
          hfit (fun hlt => hpeak_w₁ hlt o hrep hv hfit hseed)).1,
        hop_ok o hrep hv hfit hseed⟩)

/-- Lift a randomized three-address-space `Randomized.ObliviousSequenceImpl` at uniform width `w₁`
over `wordBasis isExact` to width `w₂` over `Basis.exact` using the uniform compiled pair
`adjustRandDSCode isExact C a P`, via `adjustRandDSSim` and `DSSim.liftObliv`, parametric in
`rm : ResizeMode`, `isExact : Bool`, `C`, and oversampling parameter `a : ℕ`.

Preserves `Latent` and `S.Contract`, scales `initTime`, `initPotential`, and `charge` by
`adjustRandStepFactor` (plus `adjustCallOverhead rm true` for `initTime` and
`adjustCallOverhead rm (opReadState rm)` for `charge`), and sets `initInv ν'` to require
`PackedStateInv rm w₁ w₂ cert.initFrontier t.data` for every `t ∈ ν'.support` together with
`cert.initInv` on `ν'.map fun t => ⟨t.latent, unpackState rm w₁ w₂ cert.initFrontier t.data⟩`.
Holds for all expected times in `ℝ≥0∞` (including `⊤`). The `4`-word initialization header
requirement `hinitIn_fit` implies `3 ≤ w₂`, and `cert.initFrontier` is arbitrary. In both modes
`initFrontier` is `packedWords cert.initFrontier w₁ w₂` (preserving `initFrontier = 0` when
`cert.initFrontier = 0`), while `initPeak`, `spaceBound`, and `peakSpaceBound` include
`stateBase rm`. The premises `hC` and `hw₁_fit` are guarded by `w₂ < w₁`; `hinitIn_width`,
`hinitOut_fit`, and `hfit₀_w₁` are guarded by the packed target initialization peak fit; and
`hop_ok` and `hpeak_w₁` forward the full `DSSim.liftObliv` guards (sequence validity, packed
`ObliviousPeakFits`, prefix position, state/input boundedness and width, `CodeExecStore` execution
witness, and `cert.initInv` prefix reachability). -/
@[expose] noncomputable def adjustObliviousSequence {isExact : Bool} {rm : ResizeMode}
    {C a r w₁ w₂ : ℕ} {P : DSCode rm (wordBasis isExact) r}
    {S : ObliviousSequenceSpec.{u, v}}
    (cert : Randomized.ObliviousSequenceImpl.{u, v, z} P S w₁ w₁)
    (hC : w₂ < w₁ → w₁ ≤ C * w₂)
    (hw₁_fit : w₂ < w₁ → Fits w₂ w₁)
    (hinitIn_width : Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      cert.initInput.width = w₁)
    (hout_width : cert.outWidth = w₁)
    (hinitIn_fit : PackedPortFits (inputBase true) w₁ w₂ cert.initInput.frontier)
    (hinitOut_fit : Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      PackedPortFits 0 w₁ w₂ cert.initOutLen)
    (hfit₀_w₁ : w₁ < w₂ → Fits w₂ (stateBase rm + packedWords cert.initPeak w₁ w₂) →
      Fits w₁ cert.initPeak)
    (hop_ok : ∀ {ops pref : List S.Op} {st₁ : Cslib.WordRAM.AddressSpace} (o : S.Op),
      S.ValidOpSeq ops →
      ObliviousPeakFits w₂
        (fun p op => stateBase rm + packedWords (cert.peakSpaceBound p op) w₁ w₂) [] ops →
      pref ++ [o] <+: ops → st₁.Bounded → st₁.width = w₁ → (cert.encodeOp o).Bounded →
      (∃ (T : ℝ≥0∞) (μ : PMF (AddressSpaceStore ThreeAddressSpacePort)),
        CodeExecStore w₁ P.opCode
          (callStore st₁ (cert.encodeOp o) cert.outWidth (cert.outLen o))
          (threeAddressSpacePeak (cert.peakSpaceBound pref o) (cert.encodeOp o).frontier
            (cert.outLen o)) T μ) →
      (∃ (ν₀ : PMF (LatentState cert.Latent (AddressSpaceStore ThreeAddressSpacePort)))
        (ν : PMF (SeqOutcome cert.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
        (T_pref : ℝ≥0∞)
        (t : SeqOutcome cert.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)),
        cert.initInv (ν₀.map latentStatePort) ∧
        Randomized.ExecSteps P S cert.Latent w₁ w₁ cert.outWidth cert.spaceBound
          cert.peakSpaceBound cert.encodeOp cert.outLen cert.decodeOp [] pref
          (ν₀.map SeqOutcome.ofLatentState) ν T_pref ∧
        t ∈ ν.support ∧ t.data .state = st₁) →
      (cert.encodeOp o).width = w₁ ∧
        PackedPortFits (inputBase (opReadState rm)) w₁ w₂ (cert.encodeOp o).frontier ∧
        PackedPortFits 0 w₁ w₂ (cert.outLen o))
    (hpeak_w₁ : w₁ < w₂ → ∀ {ops : List S.Op}, S.ValidOpSeq ops →
      ObliviousPeakFits w₂
        (fun pref o => stateBase rm + packedWords (cert.peakSpaceBound pref o) w₁ w₂) [] ops →
      ObliviousPeakFits w₁ cert.peakSpaceBound [] ops) :
    Randomized.ObliviousSequenceImpl.{u, v, z} (adjustRandDSCode isExact C a P) S w₂ w₂ :=
  (adjustRandDSSim P cert.outWidth cert.initFrontier cert.initPeak cert.initOutLen cert.initInput
    hC hw₁_fit (fun _ _ hfit₂ _ => hinitIn_width hfit₂) hout_width hinitIn_fit
    (fun _ _ hfit₂ _ => hinitOut_fit hfit₂)).liftObliv cert
    (adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.initCode))
    (adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.opCode))
    (by exact div_one_sub_le_adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.initCode))
    (by exact div_one_sub_le_adjustRandStepFactor C a w₁ w₂ (asMaxConstBits P.opCode))
    (fun hfit₀ => (fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
      hfit₀ (fun hlt => hfit₀_w₁ hlt hfit₀)).1)
    (fun _ hv hfit =>
      ⟨(lt_or_ge w₁ w₂).elim (fun hlt => hpeak_w₁ hlt hv hfit) fun hge =>
          hfit.of_imp fun _ _ hf =>
            (fits_src_and_tgt (Nat.zero_lt_of_lt (two_lt_of_initIn_fit hinitIn_fit))
              hf (fun hlt => absurd hlt (Nat.not_lt.mpr hge))).1,
        fun _ o _ => hop_ok o hv hfit⟩)

end Cslib.DataStructure.WordRAM.AddressSpace.WordSize

end

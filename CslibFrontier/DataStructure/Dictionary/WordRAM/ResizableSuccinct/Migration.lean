/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence
public import Mathlib.Data.Nat.Dist
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring
import CslibFrontier.Probability.PMF.Marginal

/-!
# Single-Address-Space `1 · OPT` Capacity Migration and Trajectory-Relative Dispatcher

This module formalizes single-address-space capacity migration and trajectory-relative operational
dispatch for the resizable succinct dynamic dictionary on `AddressSpace.singleResizableSig`,
combining the in-epoch dispatcher `inEpochOpCode` (`Dispatch`) with the
single-address-space `1 · OPT` streaming rebuild `migrateActiveCode`, empty-to-active initializer
`initFirstEpochCode`, and singleton collapse `deleteLastOneCode` (`Migration.Exec`) into the unified
parameter-free operational dispatcher `resizableOpCode : SCode rResize`
(`¬resizableOpCode.ReadsWidth`), and wrapping it onto the unified three-address-space ABI
(`Cslib.WordRAM.AddressSpace`) as `resizableAddressSpaceOpCode`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.resizableOpCode`: unified parameter-free
  `SCode rResize` dispatcher across `query`, `insert`, and `delete` at all capacities.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.addressSpaceEncodeWords`,
  `addressSpaceEncode`, `addressSpaceDecode`: 3-word `.input` encoding and 2-word `.output`
  decoding for `Dynamic.Op U`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.resizableAddressSpaceOpCode`:
  three-address-space wrapper embedding `resizableOpCode` on port `.state` via `Code.mapPort` with a
  5-instruction `.input` preamble and 4-instruction `.output` epilogue.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.EpochAnchorInv`, `EpochState`,
  `ReachedEpochsFit`: deterministic epoch-capacity trajectory `(dict, cap, initCount)` and
  trajectory-relative peak-frontier admissibility predicate.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.stepExactPeakWords`,
  `resizablePotential`, `resizableBaseCharge`, `resizableCharge`: exact stepwise peak word bound,
  combined hysteresis + migration potential, and parameter-free $O(1)$ expected amortized charge.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.LatentSeed`, `EpochRep`,
  `EpochSeqInv`: latent quotient-hash seed bundle and uniform-marginal sequence invariant.

## Main results

* `not_readsWidth_resizableOpCode`, `not_readsWidth_resizableAddressSpaceOpCode`: neither
  dispatcher inspects the ambient word width `w`.
* `stepExactPeakWords_inEpoch_le_succinctWords`, `stepExactPeakWords_le_succinctWords`,
  `w_mul_stepExactPeakWords_le_bits`: strict `1 · OPT` peak hardware-frontier bounds (`1355, 441`
  in-epoch and `2699, 888` across capacity-doubling/halving migrations; never `2 · OPT`).
* `resizableOpCode_step_pointwise`: per-state `CodeExecDist` step specification with pointwise
  potential-amortized cost bound and uniform-seed preservation/resampling.
* `resizableAddressSpaceOpCode_step_expected_amortized`,
  `resizableAddressSpaceOpCode_steps_expected_amortized`: single-step and multi-step
  trajectory-relative expected amortized $O(1)$ execution bounds under `ReachedEpochsFit` on the
  three-address-space ABI (per-operation charge `resizableCharge + 9`).

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4 and 6][BenderFarachColtonKuszmaulKuszmaul2024]
* [W. Kuszmaul, J. Liang, and R. Zhou, *Succinct Dynamic Rank/Select: Bypassing the Tree-Structure
  Bottleneck*, Section 5.1][KuszmaulLiangZhou2026]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (Atom CodeExecDist CodeExecPeak ThreeAddressSpacePort
  ThreeAddressSpaceSig packDSStore threeAddressSpaceStore)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized
open Cslib.DataStructure.SeedCoupled (StepOutcome SeqOutcome)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open scoped BigOperators ENNReal

attribute [local wram_arith] migratePeakWords migrateArenaWords inEpochCharge

/-! ## Section 1: ABI Register Wrappers and `Code.rename epochEmb` Bridge -/

/-- Three-word list payload encoding `Dynamic.Op U` for the read-only `.input` address space. -/
@[expose]
def addressSpaceEncodeWords {U : ℕ} : Dynamic.Op U → List ℕ
  | .query u => [0, u.val, 0]
  | .insert u v => [1, u.val, v]
  | .delete u => [2, u.val, 0]

/-- Three-word read-only `.input` address space encoding `Dynamic.Op U` at cell width `w`. -/
@[expose]
def addressSpaceEncode (w : ℕ) {U : ℕ} (o : Dynamic.Op U) : WordRAM.AddressSpace :=
  WordRAM.AddressSpace.ofList w (addressSpaceEncodeWords o)

/-- Two-word `.output` address space decoder for `Dynamic.Op U`. -/
@[expose]
def addressSpaceDecode {U : ℕ} : (o : Dynamic.Op U) → WordRAM.AddressSpace → Option o.Result
  | .query _, out =>
    match out.read? 0, out.read? 1 with
    | some tag, some val => if tag = 0 then some none else some (some val)
    | _, _ => none
  | .insert _ _, _ => some ()
  | .delete _, _ => some ()

/-- Entry argument-agreement predicate on `Fin rResize` (`mTag`, `mArgU`, `mArgV`). -/
@[expose]
noncomputable def resizableArgMatch {U : ℕ} : Dynamic.Op U → (Fin rResize → ℕ) → Prop
  | .query u, regs => regs mTag = 0 ∧ regs mArgU = u.val
  | .insert u v, regs => regs mTag = 1 ∧ regs mArgU = u.val ∧ regs mArgV = v
  | .delete u, regs => regs mTag = 2 ∧ regs mArgU = u.val

/-- `resizableArgMatch` reads only `mTag`, `mArgU` and `mArgV`. -/
private theorem resizableArgMatch.congr {U : ℕ} {o : Dynamic.Op U} {regs regs' : Fin rResize → ℕ}
    (h : resizableArgMatch o regs) (ht : regs' mTag = regs mTag) (hu : regs' mArgU = regs mArgU)
    (hv : regs' mArgV = regs mArgV) : resizableArgMatch o regs' := by
  cases o <;> simp_all only [resizableArgMatch, and_self]

private theorem argMatch_comp_epochEmb {U : ℕ} (o : Dynamic.Op U) (regs : Fin rResize → ℕ)
    (h : resizableArgMatch o regs) : argMatch o (regs ∘ epochEmb) := by
  cases o <;> simpa [argMatch, resizableArgMatch] using h

/-- Output decoder on `Fin rResize`, delegating to `decode` along `epochEmb`. -/
@[expose]
noncomputable def resizableDecode {U : ℕ} (o : Dynamic.Op U) (regs : Fin rResize → ℕ) :
    Option o.Result :=
  decode o (regs ∘ epochEmb)

/-- Every word of `addressSpaceEncodeWords o` fits in `w` bits when `o` is valid. -/
private theorem addressSpaceEncodeWords_fits {U V w : ℕ} {s_abs : Dictionary.State U}
    {o : Dynamic.Op U} (hw2 : Fits w 2) (hU : Fits w U) (hV : V ≤ 2 ^ w)
    (hval : (Dynamic.spec U V U).valid s_abs o) :
    ∀ x ∈ addressSpaceEncodeWords o, Fits w x := by
  intro x hx
  cases o with
  | insert u v =>
    simp only [addressSpaceEncodeWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by fits, u.isLt.trans hU, lt_of_lt_of_le hval.2 hV]
  | query u | delete u =>
    simp only [addressSpaceEncodeWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by fits, u.isLt.trans hU, fits_zero w]

/-- Lift `inEpochOpCode_active_exec` from `Fin rEpoch` to `Fin rResize` along `epochEmb`. -/
private theorem inEpochOpCode_rename_active_exec {U V w N n n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} (o : Dynamic.Op U) {x : SData rResize}
    (hx : SingleBounded w x) (hn : 0 < n) (hev : EpochValid U n N)
    (hval : InEpochValid V N s_abs o)
    (hfr : x.frontier = base + compactedEpochWords U V w N n)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs
      ⟨x.mem, x.frontier⟩)
    (hbase : x.regs mBase = base) (harg : resizableArgMatch o x.regs)
    (hfit : Fits w (base + inEpochPeakWords V w N n s_abs o)) :
    ∃ (z : SData rResize) (steps : ℕ),
      SingleExec w (base + inEpochPeakWords V w N n s_abs o)
        (inEpochOpCode.rename epochEmb) x steps (· = z) ∧
      resizableDecode o z.regs = some ((Dynamic.spec U V U).stepFn s_abs o).2 ∧
      SingleBounded w z ∧
      z.frontier = base + compactedEpochWords U V w N
        (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card ∧
      CompactedSplitRep base (base + offCompItems U w N) U V w N
        (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card n_init θ
        ((Dynamic.spec U V U).stepFn s_abs o).1 ⟨z.mem, z.frontier⟩ ∧
      z.regs mBase = base ∧
      (∀ addr < base, z.mem addr = x.mem addr) ∧
      steps + inEpochPotential U w N base z ≤
        inEpochPotential U w N base x + inEpochBaseCharge +
          (12 * inEpochFactor) *
            probeExcess N (qStage1 U N θ.top) (polyStage2 U N) θ.bot
              (Dictionary.dom s_abs) (opKey o) := by
  obtain ⟨y, steps, hex, hdec, hyb, hyf, hsplit_y, hy_base, hbelow, hcost⟩ :=
    inEpochOpCode_active_exec o (hx.comap epochEmb) hn hev hval hfr hsplit
      (by simpa using hbase) (argMatch_comp_epochEmb o x.regs harg) hfit
  refine ⟨y.extend epochEmb x, steps, hex.rename_eq epochEmb_injective, ?_,
    hyb.extend hx.regs_fits, hyf, hsplit_y, ?_, hbelow, hcost⟩
  · dsimp only [resizableDecode]
    have hregs : (y.extend epochEmb x).regs ∘ epochEmb = y.regs :=
      congrArg AddressSpace.Data.regs (AddressSpace.Data.comap_extend epochEmb_injective y x)
    rwa [hregs]
  · rwa [← epochEmb_rBase, AddressSpace.Data.extend_regs_apply epochEmb_injective]

/-! ## Section 2: Unified Parameter-Free Operational Dispatcher (`resizableOpCode`) -/

private noncomputable abbrev mNNew : Fin rResize := mReg 149
private noncomputable abbrev mTmpA : Fin rResize := mReg 156
private noncomputable abbrev mTmpB : Fin rResize := mReg 157

private noncomputable def resizableInsertActiveCode : SCode rResize :=
  .seq (loadAtOffCode mBase mNNew mCur 5) <|
  .seq (loadAtOffCode mBase mTmpA mCur 0) <|
  .branch (.eq mCnt mNNew)
    (.branch (.lt mTmpA mNNew)
      (inEpochOpCode.rename epochEmb)
      (.seq migrateActiveCode (inEpochOpCode.rename epochEmb)))
    (inEpochOpCode.rename epochEmb)

private noncomputable def resizableDeleteGeTwoCode : SCode rResize :=
  .seq (loadAtOffCode mBase mNNew mCur 5) <|
  .seq (.op (.exactBin .sub mTmpA mCnt mOne)) <|
  .seq (.op (.exactBin .sub mTmpB mNNew mOne)) <|
  .seq (.op (.const mCur 2)) <|
  .seq (.op (.exactBin .shiftRight mTmpB mTmpB mCur)) <|
  .branch (.lt mTmpB mTmpA)
    (inEpochOpCode.rename epochEmb)
    (.seq migrateActiveCode (inEpochOpCode.rename epochEmb))

/-- Unified parameter-free operational dispatcher (`SCode rResize`) for `query`, `insert`,
and `delete` across empty, in-epoch, `0 → 1`, `1 → 0`, and capacity-doubling/halving states. -/
noncomputable def resizableOpCode : SCode rResize :=
  .seq (loadAtOffCode mBase mCnt mCur 6) <|
  .seq (.op (.const mZero 0)) <|
  .seq (.op (.const mOne 1)) <|
  .branch (.eq mCnt mZero)
    (.branch (.eq mTag mZero)
      (.seq (.op (.const mOutTag 0)) (.op (.const mOutVal 0)))
      (.branch (.eq mTag mOne)
        initFirstEpochCode
        (.op (.copy mZero mZero))))
    (.branch (.eq mTag mZero)
      (inEpochOpCode.rename epochEmb)
      (.branch (.eq mTag mOne)
        resizableInsertActiveCode
        (.branch (.eq mCnt mOne)
          deleteLastOneCode
          resizableDeleteGeTwoCode)))

/-- `resizableOpCode` does not inspect the ambient word width `w` (`¬resizableOpCode.ReadsWidth`).
-/
theorem not_readsWidth_resizableOpCode : ¬resizableOpCode.ReadsWidth := by
  have hin : ¬(inEpochOpCode.rename epochEmb).ReadsWidth := by
    rw [AddressSpace.Code.readsWidth_rename]; exact not_readsWidth_inEpochOpCode
  simp [resizableOpCode, resizableInsertActiveCode, resizableDeleteGeTwoCode,
    AddressSpace.Op.ReadsWidth, AddressSpace.Op.exactBin,
    not_readsWidth_loadAtOffCode, not_readsWidth_initFirstEpochCode,
    not_readsWidth_deleteLastOneCode, not_readsWidth_migrateActiveCode, hin]

/-! ## Section 3: Epoch Trajectory, `1 · OPT` Peak Space, Potential, and Charges -/

/-- Epoch capacity and anchor-count invariant (`N = targetCap U n_init`):
`EpochValid U n N`, `N = targetCap U n_init`, `n = 0 ↔ n_init = 0`, and `n_init ≤ U`. -/
@[expose]
def EpochAnchorInv (U n N n_init : ℕ) : Prop :=
  EpochValid U n N ∧ N = targetCap U n_init ∧ (n = 0 ↔ n_init = 0) ∧ n_init ≤ U

/-- Deterministic post-step epoch capacity `N'` on `o : Dynamic.Op U`. -/
@[expose]
def nextEpochCap {U : ℕ} (N : ℕ) (s_abs : Dictionary.State U) (o : Dynamic.Op U) : ℕ :=
  let n := (Dictionary.dom s_abs).card
  match o with
  | .query _ => N
  | .insert _ _ =>
    if n = 0 then targetCap U 1
    else if n = N ∧ N < U then targetCap U n
    else N
  | .delete u =>
    if n = 0 then 0
    else if n = 1 then if (s_abs u).isSome then 0 else N
    else if 4 * (n - 1) < N then targetCap U n
    else N

/-- Deterministic post-step epoch anchor count `n_init'` on `o : Dynamic.Op U`. -/
@[expose]
def nextEpochInit {U : ℕ} (N n_init : ℕ) (s_abs : Dictionary.State U) (o : Dynamic.Op U) : ℕ :=
  let n := (Dictionary.dom s_abs).card
  match o with
  | .query _ => n_init
  | .insert _ _ =>
    if n = 0 then 1
    else if n = N ∧ N < U then n
    else n_init
  | .delete u =>
    if n = 0 then 0
    else if n = 1 then if (s_abs u).isSome then 0 else n_init
    else if 4 * (n - 1) < N then n
    else n_init

/-- Deterministic epoch-trajectory state `(dict, cap, initCount)`. -/
structure EpochState (U : ℕ) where
  /-- Current abstract dictionary `Fin U → Option ℕ`. -/
  dict : Dictionary.State U
  /-- Current epoch capacity (`0` when empty, `targetCap U initCount` when active). -/
  cap : ℕ
  /-- Live key count when the current epoch was initialized (`0` when empty). -/
  initCount : ℕ

/-- Initial empty `EpochState`. -/
@[expose]
def EpochState.empty (U : ℕ) : EpochState U where
  dict := Dictionary.empty U
  cap := 0
  initCount := 0

/-- Single-operation transition of `EpochState U`. -/
@[expose]
def EpochState.step {U : ℕ} (V : ℕ) (st : EpochState U) (o : Dynamic.Op U) : EpochState U where
  dict := ((Dynamic.spec U V U).stepFn st.dict o).1
  cap := nextEpochCap st.cap st.dict o
  initCount := nextEpochInit st.cap st.initCount st.dict o

/-- Epoch state reached after executing `ops : List (Dynamic.Op U)` from `st`. -/
@[expose]
def EpochState.run {U : ℕ} (V : ℕ) (st : EpochState U) : List (Dynamic.Op U) → EpochState U
  | [] => st
  | o :: os => EpochState.run V (st.step V o) os

@[simp]
theorem EpochState.run_nil {U : ℕ} (V : ℕ) (st : EpochState U) :
    EpochState.run V st [] = st := rfl

@[simp]
theorem EpochState.run_cons {U : ℕ} (V : ℕ) (st : EpochState U) (o : Dynamic.Op U)
    (os : List (Dynamic.Op U)) :
    EpochState.run V st (o :: os) = EpochState.run V (st.step V o) os := rfl

theorem EpochState.run_append {U : ℕ} (V : ℕ) (st : EpochState U)
    (xs ys : List (Dynamic.Op U)) :
    EpochState.run V st (xs ++ ys) = EpochState.run V (EpochState.run V st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons o os ih => exact ih (st.step V o)

theorem EpochState.dict_run {U : ℕ} (V : ℕ) (st : EpochState U) (ops : List (Dynamic.Op U)) :
    (EpochState.run V st ops).dict = ((Dynamic.spec U V U).run st.dict ops).1 := by
  induction ops generalizing st with
  | nil => rfl
  | cons o os ih =>
    rw [EpochState.run_cons, ih]
    rfl

theorem epochAnchorInv_empty (U : ℕ) :
    EpochAnchorInv U (Dictionary.dom (EpochState.empty U).dict).card
      (EpochState.empty U).cap (EpochState.empty U).initCount := by
  simp [EpochAnchorInv, EpochValid, EpochState.empty, Dictionary.dom_empty, targetCap]

private theorem dict_eq_empty_of_card_zero {U : ℕ} {s_abs : Dictionary.State U}
    (h0 : (Dictionary.dom s_abs).card = 0) :
    s_abs = Dictionary.empty U := by
  funext u
  by_contra hne
  exact Finset.card_ne_zero_of_mem
    (Dictionary.mem_dom_iff_isSome.mpr (Option.ne_none_iff_isSome.mp hne)) h0

private theorem card_dom_insert_bounds {U : ℕ} (s_abs : Dictionary.State U) (u : Fin U) (v : ℕ) :
    (Dictionary.dom s_abs).card ≤ (Dictionary.dom (Function.update s_abs u (some v))).card ∧
    (Dictionary.dom (Function.update s_abs u (some v))).card ≤ (Dictionary.dom s_abs).card + 1 := by
  rw [Dictionary.dom_insert]
  exact ⟨Finset.card_le_card (Finset.subset_insert u _), Finset.card_insert_le u _⟩

private theorem card_dom_insert_eq_of_card_eq_U {U : ℕ} {s_abs : Dictionary.State U}
    (hU : (Dictionary.dom s_abs).card = U) (u : Fin U) (v : ℕ) :
    (Dictionary.dom (Function.update s_abs u (some v))).card = U := by
  have huniv : Dictionary.dom s_abs = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hU])
  rw [Dictionary.dom_insert, huniv, Finset.insert_eq_of_mem (Finset.mem_univ u)]
  simp

private theorem card_dom_delete_bounds {U : ℕ} (s_abs : Dictionary.State U) (u : Fin U) :
    (Dictionary.dom s_abs).card - 1 ≤ (Dictionary.dom (Function.update s_abs u none)).card ∧
    (Dictionary.dom (Function.update s_abs u none)).card ≤ (Dictionary.dom s_abs).card := by
  by_cases hu : (s_abs u).isSome
  · rw [Dynamic.card_dom_delete_eq_of_isSome hu]
    exact ⟨le_rfl, Nat.sub_le _ _⟩
  · have hnone : s_abs u = none := Option.not_isSome_iff_eq_none.mp hu
    rw [Dynamic.card_dom_delete_eq_of_eq_none hnone]
    exact ⟨Nat.sub_le _ _, le_rfl⟩

private theorem card_dom_insert_of_card_zero {U : ℕ} {s_abs : Dictionary.State U}
    (h0 : (Dictionary.dom s_abs).card = 0) (u : Fin U) (v : ℕ) :
    (Dictionary.dom (Function.update s_abs u (some v))).card = 1 := by
  rw [dict_eq_empty_of_card_zero h0, Dictionary.dom_insert, Dictionary.dom_empty]; rfl

private theorem card_dom_step_dist_le_one {U : ℕ} (V : ℕ) (s_abs : Dictionary.State U)
    (o : Dynamic.Op U) :
    Nat.dist (Dictionary.dom s_abs).card
      (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card ≤ 1 := by
  cases o with
  | query u => simp
  | insert u v =>
    have := card_dom_insert_bounds s_abs u v
    dsimp only [Dynamic.spec, StateTransitionSpec.stepFn, Dynamic.step]; unfold Nat.dist; omega
  | delete u =>
    have := card_dom_delete_bounds s_abs u
    dsimp only [Dynamic.spec, StateTransitionSpec.stepFn, Dynamic.step]; unfold Nat.dist; omega

/-- Epoch validity after an active insert that keeps the epoch capacity. -/
private theorem epochValid_insert_keep {U N : ℕ} {s_abs : Dictionary.State U} {u : Fin U}
    {v : ℕ} (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hmig : ¬((Dictionary.dom s_abs).card = N ∧ N < U)) :
    EpochValid U (Dictionary.dom (Function.update s_abs u (some v))).card N := by
  obtain ⟨hle, h4, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
  obtain ⟨h₁, h₂⟩ := card_dom_insert_bounds s_abs u v
  refine epochValid_iff_capacity_bounds.mpr ⟨?_, by lia, hNU⟩
  rcases hle.lt_or_eq with hlt | heq
  · lia
  · have hNU' : N = U := by lia
    rw [card_dom_insert_eq_of_card_eq_U (heq.trans hNU'), hNU']

/-- Epoch validity at the new capacity after a capacity-doubling insert. -/
private theorem epochValid_insert_mig {U N : ℕ} {s_abs : Dictionary.State U} {u : Fin U}
    {v : ℕ} (hn0 : (Dictionary.dom s_abs).card ≠ 0)
    (hmig : (Dictionary.dom s_abs).card = N ∧ N < U) :
    EpochValid U (Dictionary.dom (Function.update s_abs u (some v))).card
      (targetCap U (Dictionary.dom s_abs).card) := by
  obtain ⟨h₁, h₂⟩ := card_dom_insert_bounds s_abs u v
  rw [epochValid_iff_capacity_bounds, targetCap_eq_min]
  exact ⟨by lia, by lia, min_le_right _ _⟩

/-- Epoch validity after a delete that keeps the epoch capacity. -/
private theorem epochValid_delete_keep {U N : ℕ} {s_abs : Dictionary.State U} {u : Fin U}
    (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hmig : ¬4 * ((Dictionary.dom s_abs).card - 1) < N) :
    EpochValid U (Dictionary.dom (Function.update s_abs u none)).card N := by
  obtain ⟨hle, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
  obtain ⟨h₁, h₂⟩ := card_dom_delete_bounds s_abs u
  exact epochValid_iff_capacity_bounds.mpr ⟨h₂.trans hle, by lia, hNU⟩

/-- Epoch validity at the new capacity after a delete from at least two keys. -/
private theorem epochValid_delete_mig {U N : ℕ} {s_abs : Dictionary.State U} {u : Fin U}
    (hev : EpochValid U (Dictionary.dom s_abs).card N) (hn2 : 2 ≤ (Dictionary.dom s_abs).card) :
    EpochValid U (Dictionary.dom (Function.update s_abs u none)).card
      (targetCap U (Dictionary.dom s_abs).card) := by
  obtain ⟨hle, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hev
  obtain ⟨h₁, h₂⟩ := card_dom_delete_bounds s_abs u
  rw [epochValid_iff_capacity_bounds, targetCap_eq_min]
  exact ⟨by lia, by lia, min_le_right _ _⟩

theorem epochAnchorInv_step {U V : ℕ} {st : EpochState U} {o : Dynamic.Op U}
    (hU_pos : 0 < U)
    (hinv : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hval : (Dynamic.spec U V U).valid st.dict o) :
    let st' := st.step V o
    EpochAnchorInv U (Dictionary.dom st'.dict).card st'.cap st'.initCount := by
  intro st'
  obtain ⟨hev, hcap_eq, hzero_iff, hinit_le⟩ := hinv
  set n := (Dictionary.dom st.dict).card with hn_def
  have hempty : EpochAnchorInv U 0 0 0 :=
    ⟨Or.inl ⟨rfl, rfl⟩, by simp [targetCap], Iff.rfl, Nat.zero_le U⟩
  cases o with
  | query u => exact ⟨hev, hcap_eq, hzero_iff, hinit_le⟩
  | insert u v =>
    dsimp only [st', EpochState.step, nextEpochCap, nextEpochInit]
    rw [← hn_def]
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte, card_dom_insert_of_card_zero hn0]
      exact ⟨epochValid_targetCap hU_pos, rfl, by decide, hU_pos⟩
    have hn' := (card_dom_insert_bounds st.dict u v).1
    by_cases hmig : n = st.cap ∧ st.cap < U
    · rw [ite_eq_right hn0, ite_eq_left hmig, ite_eq_right hn0, ite_eq_left hmig]
      exact ⟨epochValid_insert_mig hn0 hmig, rfl, ⟨by omega, by omega⟩, by omega⟩
    · rw [ite_eq_right hn0, ite_eq_right hmig, ite_eq_right hn0, ite_eq_right hmig]
      exact ⟨epochValid_insert_keep hev hmig, hcap_eq,
        ⟨by omega, fun h => absurd (hzero_iff.mpr h) hn0⟩, hinit_le⟩
  | delete u =>
    dsimp only [st', EpochState.step, nextEpochCap, nextEpochInit]
    rw [← hn_def]
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte, dict_eq_empty_of_card_zero hn0, Dynamic.dom_delete,
        Dictionary.dom_empty]
      exact hempty
    by_cases hn1 : n = 1
    · rw [ite_eq_right hn0, ite_eq_left hn1, ite_eq_right hn0, ite_eq_left hn1]
      by_cases hsome : (st.dict u).isSome
      · simp only [hsome, ↓reduceIte, Dynamic.card_dom_delete_eq_of_isSome hsome, ← hn_def, hn1,
          Nat.sub_self]
        exact hempty
      · rw [ite_eq_right hsome, ite_eq_right hsome,
          Dynamic.card_dom_delete_eq_of_eq_none (Option.not_isSome_iff_eq_none.mp hsome), ← hn_def]
        exact ⟨hev, hcap_eq, hzero_iff, hinit_le⟩
    obtain ⟨-, hn_le_cap, -, hcap_le_U⟩ := hev.resolve_left fun h => hn0 h.1
    have hn' := (card_dom_delete_bounds st.dict u).1
    by_cases hmig : 4 * (n - 1) < st.cap
    · rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_left hmig,
        ite_eq_right hn0, ite_eq_right hn1, ite_eq_left hmig]
      exact ⟨epochValid_delete_mig hev (by omega), rfl, ⟨by omega, by omega⟩, by omega⟩
    · rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hmig,
        ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hmig]
      exact ⟨epochValid_delete_keep hev hmig, hcap_eq,
        ⟨by omega, fun h => absurd (hzero_iff.mpr h) hn0⟩, hinit_le⟩

/-- Exact peak hardware word footprint above `base` during `resizableOpCode` on `o`. -/
@[expose]
def stepExactPeakWords {U : ℕ} (V w N : ℕ) (s_abs : Dictionary.State U)
    (o : Dynamic.Op U) : ℕ :=
  let n := (Dictionary.dom s_abs).card
  match o with
  | .query u => inEpochPeakWords V w N n s_abs (.query u)
  | .insert u v =>
    if n = 0 then compactedEpochWords U V w (targetCap U 1) 1
    else if n = N ∧ N < U then
      max (migratePeakWords U V w N n)
          (inEpochPeakWords V w (targetCap U n) n s_abs (.insert u v))
    else inEpochPeakWords V w N n s_abs (.insert u v)
  | .delete u =>
    if n = 0 then compactedEpochWords U V w 0 0
    else if n = 1 then compactedEpochWords U V w N 1
    else if 4 * (n - 1) < N then
      max (migratePeakWords U V w N n)
          (inEpochPeakWords V w (targetCap U n) n s_abs (.delete u))
    else inEpochPeakWords V w N n s_abs (.delete u)

private theorem succinctWords_mono_const {C₁ C₂ C₀₁ C₀₂ U V w m : ℕ}
    (hC : C₁ ≤ C₂) (hC₀ : C₀₁ ≤ C₀₂) :
    Dynamic.succinctWords C₁ C₀₁ U V w m ≤ Dynamic.succinctWords C₂ C₀₂ U V w m := by
  unfold Dynamic.succinctWords
  have hmul : C₁ * m * Dynamic.logLogFactor m ≤ C₂ * m * Dynamic.logLogFactor m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
  exact Nat.add_le_add (Nat.div_le_div_right (by omega)) hC₀

private theorem quotientBits_le_succ_add_one (U : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    quotientBits U n ≤ quotientBits U (n + 1) + 1 := by
  have hlog_n1 : Nat.log 2 (n + 1) ≤ Nat.log 2 n + 1 :=
    (Nat.log_mono_right (by omega : n + 1 ≤ n * 2)).trans_eq
      (Nat.log_mul_base Nat.one_lt_two (by omega))
  have hll := Dynamic.logLogFactor_mono (Nat.le_add_right n 1)
  wram_omega

private theorem migratePeakWords_le_succinctWords_succ {U V w N_old n : ℕ}
    (hw : 0 < w) (hU : Fits w U) (hn : 1 ≤ n) (hn_eq : n = N_old) (hN_lt : N_old < U) :
    migratePeakWords U V w N_old n ≤ Dynamic.succinctWords 2699 888 U V w (n + 1) := by
  subst hn_eq
  set N_new := targetCap U n
  have hN_eq : N_new = min (2 * n) U := targetCap_eq_min _ _
  have hN_new_ge : n + 1 ≤ N_new := hN_eq ▸ le_min (by omega) hN_lt
  have hN_new_2n : N_new ≤ 2 * n := hN_eq ▸ min_le_left _ _
  have hN_new_U : N_new ≤ U := hN_eq ▸ min_le_right _ _
  have hqv_opt := quotient_val_bits_le_optBits (U := U) (V := V) (n := n + 1)
  have hll_n1 := Dynamic.one_le_logLogFactor (n + 1)
  have h_ibits : ∀ N_k, quotientBits U N_k ≤ quotientBits U (n + 1) + 6 →
      compactedItemWords U V w N_k n ≤
        (Dynamic.optBits U V (n + 1) + 11 * (n + 1) * Dynamic.logLogFactor (n + 1) + w - 1) / w +
          2 := by
    intro N_k hqk
    have hm1 : n * (quotientBits U N_k + valBits V) ≤
        (n + 1) * (quotientBits U (n + 1) + valBits V) + 6 * (n + 1) :=
      (Nat.mul_le_mul (Nat.le_add_right n 1) (by omega :
        quotientBits U N_k + valBits V ≤ quotientBits U (n + 1) + valBits V + 6)).trans_eq (by ring)
    have h6 : 6 * (n + 1) ≤ 6 * (n + 1) * Dynamic.logLogFactor (n + 1) :=
      Nat.le_mul_of_pos_right _ hll_n1
    have h11 : 5 * (n + 1) * Dynamic.logLogFactor (n + 1) +
        6 * (n + 1) * Dynamic.logLogFactor (n + 1) =
        11 * (n + 1) * Dynamic.logLogFactor (n + 1) := by ring
    exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2
  have har : migrateArenaWords U V w n N_new n ≤
      (Dynamic.optBits U V (n + 1) + 11 * (n + 1) * Dynamic.logLogFactor (n + 1) + w - 1) / w +
        8 :=
    Nat.add_le_add_right (max_le
      (h_ibits n ((quotientBits_le_succ_add_one U hn).trans (by omega)))
      (h_ibits N_new (quotientBits_le_add_six_of_le_four_mul U hN_new_ge (by omega)))) 6
  have hm_old := offCompItems_le_div_metaBits hw hN_lt.le hU.le (by omega : n ≤ 4 * (n + 1))
  have hm_new := offCompItems_le_div_metaBits hw hN_new_U hU.le (by omega : N_new ≤ 4 * (n + 1))
  set M := 1344 * (n + 1) * Dynamic.logLogFactor (n + 1)
  set I := Dynamic.optBits U V (n + 1) + 11 * (n + 1) * Dynamic.logLogFactor (n + 1)
  have hc1 := BitPackedArray.ceil_div_add_le M M w
  have hc2 := BitPackedArray.ceil_div_add_le (M + M) I w
  have htot : M + M + I =
      Dynamic.optBits U V (n + 1) + 2699 * (n + 1) * Dynamic.logLogFactor (n + 1) := by
    dsimp only [M, I]
    ring
  rw [htot] at hc2
  dsimp only [N_new] at hm_new har
  wram_omega

/-- **In-Epoch Tight `1 · OPT` Peak Word-Space Bound
(`stepExactPeakWords_inEpoch_le_succinctWords`):**
Whenever `(Dynamic.spec U V U).valid s_abs o` holds and `o` does not trigger active capacity
migration, `stepExactPeakWords V w N s_abs o ≤ Dynamic.succinctWords 1355 441 U V w (max n n')`. -/
theorem stepExactPeakWords_inEpoch_le_succinctWords {U V w N : ℕ}
    {s_abs : Dictionary.State U} {o : Dynamic.Op U}
    (hw : 0 < w) (hU : Fits w U) (hU_pos : 0 < U) (hV_pos : 0 < V)
    (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hval : (Dynamic.spec U V U).valid s_abs o)
    (hno_mig :
      (∀ u v, o = .insert u v → (Dictionary.dom s_abs).card ≠ 0 →
        ¬((Dictionary.dom s_abs).card = N ∧ N < U)) ∧
      (∀ u, o = .delete u → 2 ≤ (Dictionary.dom s_abs).card →
        ¬(4 * ((Dictionary.dom s_abs).card - 1) < N))) :
    let n := (Dictionary.dom s_abs).card
    let n' := (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card
    stepExactPeakWords V w N s_abs o ≤ Dynamic.succinctWords 1355 441 U V w (max n n') := by
  intro n n'
  cases o with
  | query u =>
    exact inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos hev ⟨hval, hev⟩
  | insert u v =>
    dsimp only [stepExactPeakWords]
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0,
        show max n n' = 1 by rw [hn0, show n' = 1 from card_dom_insert_of_card_zero hn0 u v]; rfl]
      exact compactedEpochWords_le_succinctWords hw hU hU_pos hV_pos (epochValid_targetCap hU_pos)
    have hnot := hno_mig.1 u v rfl hn0
    rw [ite_eq_right hn0, ite_eq_right hnot]
    exact inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos hev
      ⟨hval, epochValid_insert_keep hev hnot⟩
  | delete u =>
    dsimp only [stepExactPeakWords]
    have hmax : max n n' = n := Nat.max_eq_left (card_dom_delete_bounds s_abs u).2
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0, hmax, hn0]
      exact compactedEpochWords_le_succinctWords hw hU hU_pos hV_pos (Or.inl ⟨rfl, rfl⟩)
    by_cases hn1 : n = 1
    · rw [ite_eq_right hn0, ite_eq_left hn1, hmax, hn1]
      exact compactedEpochWords_le_succinctWords hw hU hU_pos hV_pos (hn1 ▸ hev)
    have hnot := hno_mig.2 u rfl (by omega)
    rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hnot]
    exact inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos hev
      ⟨hval, epochValid_delete_keep hev hnot⟩

/-- **`1 · OPT` Stepwise Peak Word-Space Bound (`stepExactPeakWords_le_succinctWords`):**
Across **every** admissible operation `o` (in-epoch, `0 → 1`, `1 → 0`, capacity-doubling, and
capacity-halving migrations), `stepExactPeakWords V w N s_abs o` never exceeds
`Dynamic.succinctWords 2699 888 U V w (max n n')` — strictly `1 · OPT(U, V, max n n')` plus
`O((max n n') log log (max n n'))` bits, never `2 · OPT`. -/
theorem stepExactPeakWords_le_succinctWords {U V w N : ℕ}
    {s_abs : Dictionary.State U} {o : Dynamic.Op U}
    (hw : 0 < w) (hU : Fits w U) (hU_pos : 0 < U) (hV_pos : 0 < V)
    (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hval : (Dynamic.spec U V U).valid s_abs o) :
    let n := (Dictionary.dom s_abs).card
    let n' := (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card
    stepExactPeakWords V w N s_abs o ≤ Dynamic.succinctWords 2699 888 U V w (max n n') := by
  intro n n'
  have hlift : ∀ m, Dynamic.succinctWords 1355 441 U V w m ≤
      Dynamic.succinctWords 2699 888 U V w m :=
    fun _ => succinctWords_mono_const (by decide) (by decide)
  by_cases hmig : (∃ u v, o = .insert u v ∧ n ≠ 0 ∧ n = N ∧ N < U) ∨
      (∃ u, o = .delete u ∧ 2 ≤ n ∧ 4 * (n - 1) < N)
  swap
  · exact (stepExactPeakWords_inEpoch_le_succinctWords hw hU hU_pos hV_pos hev hval
      ⟨fun u v ho hn0 hm => hmig (.inl ⟨u, v, ho, hn0, hm⟩),
        fun u ho hn2 hm => hmig (.inr ⟨u, ho, hn2, hm⟩)⟩).trans (hlift _)
  obtain ⟨-, hn_le_N, -, hN_le_U⟩ := hev.resolve_left fun h => by
    rcases hmig with ⟨-, -, -, hn0, -⟩ | ⟨-, -, hn2, -⟩ <;> omega
  rcases hmig with ⟨u, v, rfl, hn0, hm⟩ | ⟨u, rfl, hn2, hm⟩
  · dsimp only [stepExactPeakWords]
    rw [ite_eq_right hn0, ite_eq_left hm]
    obtain ⟨hn_le_n', hn'_le_n1⟩ : n ≤ n' ∧ n' ≤ n + 1 := card_dom_insert_bounds s_abs u v
    refine max_le ?_ ((inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos
      (epochValid_targetCap (by omega)) ⟨hval, epochValid_insert_mig hn0 hm⟩).trans (hlift _))
    rw [Nat.max_eq_right hn_le_n']
    rcases eq_or_lt_of_le hn_le_n' with hn'_eq | hn'_gt
    · rw [← hn'_eq]; exact migratePeakWords_le_succinctWords hw hU (by omega) hev
    · rw [show n' = n + 1 by omega]
      exact migratePeakWords_le_succinctWords_succ hw hU (by omega) hm.1 hm.2
  · dsimp only [stepExactPeakWords]
    rw [ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1), ite_eq_left hm]
    refine max_le ?_ ((inEpochPeakWords_le_succinctWords hw hU hU_pos hV_pos
      (epochValid_targetCap (by omega)) ⟨hval, epochValid_delete_mig hev hn2⟩).trans (hlift _))
    rw [Nat.max_eq_left (card_dom_delete_bounds s_abs u).2]
    exact migratePeakWords_le_succinctWords hw hU (by omega) hev

/-- **`1 · OPT` Stepwise Peak Bit-Space Bound (`w_mul_stepExactPeakWords_le_bits`):**
Multiplying `stepExactPeakWords V w N s_abs o` by `w` never exceeds
`Dynamic.optBits U V (max n n') + 2699 * (max n n') * Dynamic.logLogFactor (max n n') + 889 * w`
bits across all dynamic operations and capacity migrations. -/
theorem w_mul_stepExactPeakWords_le_bits {U V w N : ℕ}
    {s_abs : Dictionary.State U} {o : Dynamic.Op U}
    (hw : 0 < w) (hU : Fits w U) (hU_pos : 0 < U) (hV_pos : 0 < V)
    (hev : EpochValid U (Dictionary.dom s_abs).card N)
    (hval : (Dynamic.spec U V U).valid s_abs o) :
    let m := max (Dictionary.dom s_abs).card
      (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card
    w * stepExactPeakWords V w N s_abs o ≤
      Dynamic.optBits U V m + 2699 * m * Dynamic.logLogFactor m + 889 * w := by
  intro m
  calc w * stepExactPeakWords V w N s_abs o
      ≤ w * Dynamic.succinctWords 2699 888 U V w m :=
        Nat.mul_le_mul_left w (stepExactPeakWords_le_succinctWords hw hU hU_pos hV_pos hev hval)
    _ ≤ Dynamic.optBits U V m + 2699 * m * Dynamic.logLogFactor m + (888 + 1) * w :=
        succinctWords_mul_w_le_bits 2699 888 U V w m

/-- Trajectory-relative address-space fit predicate (`ReachedEpochsFit`): requires
`Fits w (base + stepExactPeakWords V w st_t.cap st_t.dict o_t)` only at epoch states `st_t`
reached along `ops`, never globally across `U`. -/
@[expose]
def ReachedEpochsFit {U : ℕ} (V w base : ℕ) (st : EpochState U) :
    List (Dynamic.Op U) → Prop
  | [] => True
  | o :: os =>
    Fits w (base + stepExactPeakWords V w st.cap st.dict o) ∧
      ReachedEpochsFit V w base (st.step V o) os

@[simp]
theorem reachedEpochsFit_nil {U : ℕ} (V w base : ℕ) (st : EpochState U) :
    ReachedEpochsFit V w base st [] ↔ True := Iff.rfl

@[simp]
theorem reachedEpochsFit_cons {U : ℕ} (V w base : ℕ) (st : EpochState U)
    (o : Dynamic.Op U) (os : List (Dynamic.Op U)) :
    ReachedEpochsFit V w base st (o :: os) ↔
      Fits w (base + stepExactPeakWords V w st.cap st.dict o) ∧
        ReachedEpochsFit V w base (st.step V o) os := Iff.rfl

/-- Combined potential function for the resizable succinct dictionary:
`inEpochPotential` (slab/tail hysteresis) plus `(2 * migLinearFactor) * Nat.dist n n_init`
(epoch-migration potential, zero at epoch creation `n = n_init` and when empty `n = n_init = 0`). -/
@[expose, local wram_arith]
noncomputable def resizablePotential (U w N n n_init base : ℕ) {r : ℕ} (x : SData r) : ℕ :=
  inEpochPotential U w N base x + (2 * migLinearFactor) * Nat.dist n n_init

@[simp]
theorem resizablePotential_zero (U w base : ℕ) {r : ℕ} (x : SData r) :
    resizablePotential U w 0 0 0 base x = 0 := by
  unfold resizablePotential inEpochPotential slotPotential numBuckets bucketBits
  simp

/-- Parameter-free base charge before adding `(12 * inEpochFactor) * probeExcess`. -/
@[local wram_arith] noncomputable def resizableBaseCharge : ℕ :=
  max initFirstCharge (max deleteLastOneCharge (inEpochCharge + 2 * migLinearFactor)) + 50

/-- Parameter-free $O(1)$ expected amortized instruction charge per operation across all
`query`, `insert`, and `delete` steps (including capacity-doubling and capacity-halving rebuilds).
-/
noncomputable def resizableCharge : ℕ :=
  resizableBaseCharge + 60 * inEpochFactor

/-! ## Section 4: Latent Seed Bundle, Pointwise Step Execution, and Expected Amortized Bounds -/

/-- Latent quotient-hash seed coupled with its active epoch capacity `cap`. -/
structure LatentSeed (U : ℕ) where
  /-- Current epoch capacity (`0` when the dictionary is empty). -/
  cap : ℕ
  /-- Quotient-hash seed for capacity `cap`. -/
  seed : QuotHashSeed U cap

/-- Extract a `QuotHashSeed U N` from `ls : LatentSeed U` without dependent casts in callers. -/
noncomputable def LatentSeed.seedAt {U : ℕ} (N : ℕ) (ls : LatentSeed U) : QuotHashSeed U N :=
  if h : ls.cap = N then h ▸ ls.seed else Classical.arbitrary (QuotHashSeed U N)

@[simp]
theorem LatentSeed.seedAt_mk {U : ℕ} (N : ℕ) (θ : QuotHashSeed U N) :
    (LatentSeed.mk N θ).seedAt N = θ :=
  dite_eq_left rfl

/-- Canonical empty latent seed (`cap = 0`). -/
noncomputable def LatentSeed.empty (U : ℕ) : LatentSeed U :=
  ⟨0, Classical.arbitrary (QuotHashSeed U 0)⟩

@[simp]
theorem LatentSeed.empty_cap (U : ℕ) : (LatentSeed.empty U).cap = 0 := by rfl

/-- Per-state representation coupling `st : EpochState U`, `ls : LatentSeed U`, and
`x : SData rResize`. -/
structure EpochRep (U V w base : ℕ) (st : EpochState U)
    (ls : LatentSeed U) (x : SData rResize) : Prop where
  cap_eq : ls.cap = st.cap
  compacted_rep : CompactedRep U V w st.cap (Dictionary.dom st.dict).card st.initCount base
    st.dict x
  base_reg_eq : x.regs mBase = base
  active_split : 0 < (Dictionary.dom st.dict).card →
    CompactedSplitRep base (base + offCompItems U w st.cap) U V w st.cap
      (Dictionary.dom st.dict).card st.initCount (ls.seedAt st.cap) st.dict ⟨x.mem, x.frontier⟩

theorem EpochRep.withRegs {U V w base : ℕ} {st : EpochState U} {ls : LatentSeed U}
    {x : SData rResize} {regs : Fin rResize → ℕ}
    (hrep : EpochRep U V w base st ls x) (hregs : ∀ i, Fits w (regs i))
    (hbase : regs mBase = base) :
    EpochRep U V w base st ls ⟨regs, x.addressSpaces⟩ :=
  let hb := hrep.compacted_rep.bounded
  ⟨hrep.cap_eq,
    ⟨⟨⟨hregs, hb.bdd.2⟩, hb.width_eq, hb.frontier_fits⟩,
      hrep.compacted_rep.frontier_eq, hrep.compacted_rep.root_hdr,
      hrep.compacted_rep.fits_U, hrep.compacted_rep.pos_U, hrep.compacted_rep.pos_V,
      hrep.compacted_rep.card_eq, hrep.compacted_rep.vals_lt, hrep.compacted_rep.epoch_inv,
      hrep.compacted_rep.active_inv⟩,
    hbase, hrep.active_split⟩

/-- Expectation of a pointwise bound `f ≤ g + (B + c * p)` on the support of `μ`. -/
private theorem tsum_mul_le_of_le {α : Type*} (μ : PMF α) {f g p : α → ℝ≥0∞} {B c P : ℝ≥0∞}
    (h : ∀ a ∈ μ.support, f a ≤ g a + (B + c * p a)) (hp : ∑' a, μ a * p a ≤ P) :
    ∑' a, μ a * f a ≤ ∑' a, μ a * g a + (B + c * P) :=
  calc ∑' a, μ a * f a ≤ ∑' a, μ a * (g a + (B + c * p a)) :=
        Cslib.Probability.PMF.tsum_mul_mono_support μ h
    _ = ∑' a, μ a * g a + (B + c * ∑' a, μ a * p a) := by
        simp only [mul_add _ (g _), tsum_add]
        congr 1
        simpa only [add_comm B] using Cslib.Probability.PMF.tsum_mul_affine μ p c B
    _ ≤ _ := by gcongr

/-- The conclusion of `resizableOpCode_step_pointwise` for a remainder `c` of `resizableOpCode`:
run from `x`, after `k` instructions spent since the entry state `x₀`, `c` re-establishes
`EpochRep` for `st.step V o` with the right seed distribution, and `k` plus its expected cost
is paid for by the potential and the charges at `x₀`. The rules `StepCert.seq`, `const`,
`exactBin`, `loadAtOff`, `branch_pos` and `branch_neg` walk down the dispatcher, adding each
instruction to `k`. -/
private def StepCert (U V w base : ℕ) (st : EpochState U) (ls : LatentSeed U) (o : Dynamic.Op U)
    (x₀ : SData rResize) (k : ℕ) (c : SCode rResize) (x : SData rResize) : Prop :=
  let n := (Dictionary.dom st.dict).card
  let st' := st.step V o
  let n' := (Dictionary.dom st'.dict).card
  let L_peak := base + stepExactPeakWords V w st.cap st.dict o
  let θ := ls.seedAt st.cap
  ∃ (μ_out : PMF (StepOutcome (LatentSeed U) o.Result (SData rResize))) (T_out : ℝ≥0∞),
    CodeExecDist w c x (fun _ => L_peak) T_out (μ_out.map StepOutcome.data) ∧
    (∀ q ∈ μ_out.support,
      EpochRep U V w base st' q.latent q.data ∧
      q.result = ((Dynamic.spec U V U).stepFn st.dict o).2 ∧
      resizableDecode o q.data.regs = some q.result ∧
      (∀ addr < base, q.data.mem addr = x₀.mem addr)) ∧
    (0 < n' →
      if st'.cap = st.cap then
        0 < n ∧ μ_out.map (fun q => q.latent.seedAt st.cap) = PMF.pure θ
      else
        μ_out.map (fun q => q.latent.seedAt st'.cap) =
          PMF.uniformOfFintype (QuotHashSeed U st'.cap)) ∧
    ((k : ℝ≥0∞) + T_out) + (∑' q, μ_out q *
        (resizablePotential U w st'.cap n' st'.initCount base q.data : ℝ≥0∞)) ≤
      (resizablePotential U w st.cap n st.initCount base x₀ : ℝ≥0∞) +
        ((resizableBaseCharge : ℝ≥0∞) +
          if 0 < n then
            (12 * inEpochFactor : ℝ≥0∞) *
              (probeExcess st.cap (qStage1 U st.cap θ.top) (polyStage2 U st.cap) θ.bot
                (Dictionary.dom st.dict) (opKey o) : ℝ≥0∞)
          else 0)

private theorem holds_eq_iff {a b : Fin rResize} {x : SData rResize} :
    (Cond.eq a b).Holds ⟨x.regs, fun _ => 0⟩ ↔ x.regs a = x.regs b := Iff.rfl

private theorem holds_lt_iff {a b : Fin rResize} {x : SData rResize} :
    (Cond.lt a b).Holds ⟨x.regs, fun _ => 0⟩ ↔ x.regs a < x.regs b := Iff.rfl

namespace StepCert

variable {U V w base : ℕ} {st : EpochState U} {ls : LatentSeed U} {o : Dynamic.Op U}
  {x₀ x : SData rResize} {k : ℕ}


private theorem seq {c₁ c₂ : SCode rResize} {y : SData rResize} {T₁ : ℕ}
    (h₁ : SingleExec w (base + stepExactPeakWords V w st.cap st.dict o) c₁ x T₁ (· = y))
    (h₂ : StepCert U V w base st ls o x₀ (k + T₁) c₂ y) :
    StepCert U V w base st ls o x₀ k (.seq c₁ c₂) x := by
  obtain ⟨μ, T, hex, hout, hseed, hcost⟩ := h₂
  exact ⟨μ, T₁ + T, (CodeExecDist.of_codeExecPeak h₁).seq_pure hex, hout, hseed,
    by simpa only [Nat.cast_add, add_assoc] using hcost⟩

private theorem set_regs_mReg {x : SData rResize} {i j : Fin 160} {v : ℕ} :
    (x.set (mReg j) v).regs (mReg i) = if i = j then v else x.regs (mReg i) := by
  simp only [AddressSpace.Data.set_regs, Function.update_apply, mReg_inj]

/-- Register-only prefix agreement with entry state `x₀`: same memory, frontier, `mBase`, and
`resizableArgMatch o`, while staying `w`-bounded. -/
private structure RegAgree (w : ℕ) {U : ℕ} (o : Dynamic.Op U) (base : ℕ)
    (x₀ x : SData rResize) : Prop where
  bounded : SingleBounded w x
  mem_eq : x.mem = x₀.mem
  frontier_eq : x.frontier = x₀.frontier
  base_eq : x.regs mBase = base
  arg : resizableArgMatch o x.regs

private theorem RegAgree.set {w U base : ℕ} {o : Dynamic.Op U} {x₀ x : SData rResize}
    (h : RegAgree w o base x₀ x) {i : Fin 160} {v : ℕ} (hv : Fits w v)
    (hi : 4 < i.val := by decide) :
    RegAgree w o base x₀ (x.set (mReg i) v) := by
  have hne (j : Fin 160) (hj : j.val ≤ 4) : (x.set (mReg i) v).regs (mReg j) = x.regs (mReg j) :=
    Function.update_of_ne (mReg_ne fun e => by have := congrArg Fin.val e; omega) _ _
  exact ⟨h.bounded.set hv, h.mem_eq, h.frontier_eq, (hne 0 (by decide)).trans h.base_eq,
    h.arg.congr (hne 2 (by decide)) (hne 3 (by decide)) (hne 4 (by decide))⟩

private theorem const {i : Fin 160} {v : ℕ} {c : SCode rResize}
    (ha : RegAgree w o base x₀ x)
    (hL : x₀.frontier ≤ base + stepExactPeakWords V w st.cap st.dict o)
    (hv : Fits w v)
    (h : RegAgree w o base x₀ (x.set (mReg i) v) →
      StepCert U V w base st ls o x₀ (k + 1) c (x.set (mReg i) v))
    (hi : 4 < i.val := by decide) :
    StepCert U V w base st ls o x₀ k (.seq (.op (.const (mReg i) v)) c) x :=
  .seq (SingleExec.const (ha.frontier_eq.symm ▸ hL) hv) (h (ha.set hv hi))

private theorem exactBin {f : BinOp} {d : Fin 160} {i j : Fin rResize} {v : ℕ}
    {c : SCode rResize}
    (ha : RegAgree w o base x₀ x)
    (hL : x₀.frontier ≤ base + stepExactPeakWords V w st.cap st.dict o)
    (heval : f.evalExact (x.regs i) (x.regs j) = some v) (hv : Fits w v)
    (h : RegAgree w o base x₀ (x.set (mReg d) v) →
      StepCert U V w base st ls o x₀ (k + 1) c (x.set (mReg d) v))
    (hd : 4 < d.val := by decide) :
    StepCert U V w base st ls o x₀ k (.seq (.op (.exactBin f (mReg d) i j)) c) x :=
  .seq (SingleExec.exactBin (ha.frontier_eq.symm ▸ hL) heval hv)
    (h (ha.set hv hd))

private theorem loadAtOff {rDst : Fin 160} {off v : ℕ} {c : SCode rResize}
    (ha : RegAgree w o base x₀ x)
    (hL : x₀.frontier ≤ base + stepExactPeakWords V w st.cap st.dict o)
    (hoff : Fits w off) (hlt : base + off < x₀.frontier) (hv : x₀.mem (base + off) = v)
    (h : RegAgree w o base x₀ ((x.set mCur (base + off)).set (mReg rDst) v) →
      StepCert U V w base st ls o x₀ (k + 3) c ((x.set mCur (base + off)).set (mReg rDst) v))
    (hr : 4 < rDst.val := by decide) :
    StepCert U V w base st ls o x₀ k (.seq (loadAtOffCode mBase (mReg rDst) mCur off) c) x :=
  let ⟨hex, _⟩ := loadAtOffCode_exec (rDst := mReg rDst) ha.bounded (ha.frontier_eq.symm ▸ hL)
    (mReg_ne (by decide)) ha.base_eq hoff (ha.frontier_eq.symm ▸ hlt)
  have hvx : x.mem (base + off) = v := (congrFun ha.mem_eq _).trans hv
  .seq (hvx ▸ hex)
    (h ((ha.set (ha.bounded.frontier_fits.of_le (ha.frontier_eq.symm ▸ hlt).le)).set
      (hvx ▸ ha.bounded.mem_fits _) hr))

private theorem branch_pos {cond : Cond rResize} {pos neg : SCode rResize}
    (hc : cond.Holds ⟨x.regs, fun _ => 0⟩) (h : StepCert U V w base st ls o x₀ (k + 1) pos x) :
    StepCert U V w base st ls o x₀ k (.branch cond pos neg) x := by
  obtain ⟨μ, T, hex, hout, hseed, hcost⟩ := h
  exact ⟨μ, T + 1, hex.branch_pos hc, hout, hseed, by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℝ≥0∞)] using hcost⟩

private theorem branch_neg {cond : Cond rResize} {pos neg : SCode rResize}
    (hc : ¬cond.Holds ⟨x.regs, fun _ => 0⟩) (h : StepCert U V w base st ls o x₀ (k + 2) neg x) :
    StepCert U V w base st ls o x₀ k (.branch cond pos neg) x := by
  obtain ⟨μ, T, hex, hout, hseed, hcost⟩ := h
  exact ⟨μ, T + 2, hex.branch_neg hc, hout, hseed,
    by simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc, add_comm (2 : ℝ≥0∞)] using hcost⟩

/-- Dispatch on `mTag` (`0` = query, `1` = insert, else delete) given `mZero = 0`, `mOne = 1`. -/
private theorem dispatchOp {cQ cI cD : SCode rResize}
    (harg : resizableArgMatch o x.regs) (hz : x.regs mZero = 0) (ho : x.regs mOne = 1)
    (hQ : ∀ u, o = .query u → StepCert U V w base st ls (.query u) x₀ (k + 1) cQ x)
    (hI : ∀ u v, o = .insert u v → StepCert U V w base st ls (.insert u v) x₀ (k + 3) cI x)
    (hD : ∀ u, o = .delete u → StepCert U V w base st ls (.delete u) x₀ (k + 4) cD x) :
    StepCert U V w base st ls o x₀ k
      (.branch (.eq mTag mZero) cQ (.branch (.eq mTag mOne) cI cD)) x := by
  cases o with
  | query u => exact .branch_pos (Cond.holds_eq.mpr (harg.1.trans hz.symm)) (hQ u rfl)
  | insert u v =>
    exact .branch_neg (mt holds_eq_iff.mp (by rw [harg.1, hz]; decide)) <|
      .branch_pos (Cond.holds_eq.mpr (harg.1.trans ho.symm)) (hI u v rfl)
  | delete u =>
    exact .branch_neg (mt holds_eq_iff.mp (by rw [harg.1, hz]; decide)) <|
      .branch_neg (mt holds_eq_iff.mp (by rw [harg.1, ho]; decide)) (hD u rfl)

/-- A deterministic remainder ending in the single outcome `q`. -/
private theorem of_pure {c : SCode rResize} {T : ℕ}
    (q : StepOutcome (LatentSeed U) o.Result (SData rResize))
    (hex : SingleExec w (base + stepExactPeakWords V w st.cap st.dict o) c x T (· = q.data))
    (hrep : EpochRep U V w base (st.step V o) q.latent q.data)
    (hres : q.result = ((Dynamic.spec U V U).stepFn st.dict o).2)
    (hdec : resizableDecode o q.data.regs = some q.result)
    (hbel : ∀ addr < base, q.data.mem addr = x₀.mem addr)
    (hseed : 0 < (Dictionary.dom (st.step V o).dict).card →
      (st.step V o).cap = st.cap ∧ 0 < (Dictionary.dom st.dict).card ∧ q.latent = ls)
    (hcost : k + T + resizablePotential U w (st.step V o).cap
        (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount base q.data ≤
      resizablePotential U w st.cap (Dictionary.dom st.dict).card st.initCount base x₀ +
        resizableBaseCharge +
          if 0 < (Dictionary.dom st.dict).card then
            12 * inEpochFactor * probeExcess st.cap (qStage1 U st.cap (ls.seedAt st.cap).top)
              (polyStage2 U st.cap) (ls.seedAt st.cap).bot (Dictionary.dom st.dict) (opKey o)
          else 0) :
    StepCert U V w base st ls o x₀ k c x := by
  refine ⟨PMF.pure q, T, (CodeExecDist.of_codeExecPeak hex).congr_dist (by simp) le_rfl,
    fun q' hq' => ?_, fun hn' => ?_, ?_⟩
  · obtain rfl := Set.mem_singleton_iff.mp (PMF.support_pure q ▸ hq')
    exact ⟨hrep, hres, hdec, hbel⟩
  · obtain ⟨hcap, hn, hl⟩ := hseed hn'
    rw [ite_eq_left hcap]; exact ⟨hn, by simp [hl]⟩
  · rw [Probability.PMF.tsum_pure_mul, ← add_assoc]
    have hc := (Nat.cast_le (α := ℝ≥0∞)).mpr hcost
    push_cast [Nat.cast_ite] at hc
    exact hc

/-- A deterministic remainder that leaves the dictionary empty. -/
private theorem of_empty {c : SCode rResize} {T : ℕ}
    (q : StepOutcome (LatentSeed U) o.Result (SData rResize))
    (hex : SingleExec w (base + stepExactPeakWords V w st.cap st.dict o) c x T (· = q.data))
    (hdict : (st.step V o).dict = Dictionary.empty U) (hcap : (st.step V o).cap = 0)
    (hinit : (st.step V o).initCount = 0) (hl : q.latent.cap = 0)
    (hrep : CompactedRep U V w 0 0 0 base (Dictionary.empty U) q.data)
    (hbase : q.data.regs mBase = base)
    (hres : q.result = ((Dynamic.spec U V U).stepFn st.dict o).2)
    (hdec : resizableDecode o q.data.regs = some q.result)
    (hbel : ∀ addr < base, q.data.mem addr = x₀.mem addr)
    (hsteps : k + T ≤ resizableBaseCharge) :
    StepCert U V w base st ls o x₀ k c x := by
  have hn' : (Dictionary.dom (st.step V o).dict).card = 0 := by
    rw [hdict, Dictionary.dom_empty]; rfl
  refine of_pure q hex
    ⟨hl.trans hcap.symm, by rwa [hcap, hinit, hdict, Dictionary.dom_empty],
    hbase, fun hpos => absurd hn' hpos.ne'⟩ hres hdec hbel (fun hpos => absurd hn' hpos.ne') ?_
  rw [hcap, hn', hinit, resizablePotential_zero]; omega

/-- A randomized remainder that transitions to a fresh epoch of capacity `N_new ≠ st.cap` with a
uniformly resampled `QuotHashSeed U N_new`, producing state `zOf θ'` for each seed `θ'`. -/
private theorem of_uniform {N_new : ℕ} {c : SCode rResize}
    {zOf : QuotHashSeed U N_new → SData rResize} {T : ℝ≥0∞}
    (hcap : (st.step V o).cap = N_new) (hcap_ne : (st.step V o).cap ≠ st.cap)
    (hev' : EpochValid U (Dictionary.dom (st.step V o).dict).card N_new)
    (hex : CodeExecDist w c x
      (fun _ => base + stepExactPeakWords V w st.cap st.dict o) T
      ((PMF.uniformOfFintype (QuotHashSeed U N_new)).map zOf))
    (hout : ∀ θ',
      SingleBounded w (zOf θ') ∧
      (zOf θ').frontier = base + compactedEpochWords U V w N_new
        (Dictionary.dom (st.step V o).dict).card ∧
      CompactedSplitRep base (base + offCompItems U w N_new) U V w N_new
        (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount θ' (st.step V o).dict
        ⟨(zOf θ').mem, (zOf θ').frontier⟩ ∧
      (zOf θ').regs mBase = base ∧
      resizableDecode o (zOf θ').regs = some ((Dynamic.spec U V U).stepFn st.dict o).2 ∧
      (∀ addr < base, (zOf θ').mem addr = x₀.mem addr))
    (hcost : ((k : ℝ≥0∞) + T) +
        ((∑' θ', PMF.uniformOfFintype (QuotHashSeed U N_new) θ' *
          (inEpochPotential U w N_new base (zOf θ') : ℝ≥0∞)) +
          (((2 * migLinearFactor) *
            Nat.dist (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount : ℕ) :
              ℝ≥0∞)) ≤
      (resizablePotential U w st.cap (Dictionary.dom st.dict).card st.initCount base x₀ : ℝ≥0∞) +
        (resizableBaseCharge : ℝ≥0∞)) :
    StepCert U V w base st ls o x₀ k c x := by
  subst hcap
  let μ_u := PMF.uniformOfFintype (QuotHashSeed U (st.step V o).cap)
  let mkOut (θ' : QuotHashSeed U (st.step V o).cap) :
      StepOutcome (LatentSeed U) o.Result (SData rResize) :=
    ⟨⟨(st.step V o).cap, θ'⟩, zOf θ', ((Dynamic.spec U V U).stepFn st.dict o).2⟩
  refine ⟨μ_u.map mkOut, T,
    hex.congr_dist (PMF.map_comp mkOut μ_u StepOutcome.data).symm le_rfl,
    fun q hq => ?_, fun _ => ?_, ?_⟩
  · rw [PMF.mem_support_map_iff] at hq
    obtain ⟨θ', _, rfl⟩ := hq
    obtain ⟨hzb, hzf, hsp, hzb_reg, hdec, hbel⟩ := hout θ'
    exact ⟨⟨rfl, compactedRep_of_split hzb hzf hev' hsp, hzb_reg,
      fun _ => by simpa only [mkOut, LatentSeed.seedAt_mk] using hsp⟩, rfl, hdec, hbel⟩
  · rw [ite_eq_right hcap_ne]
    exact Cslib.Probability.PMF.map_map_eq_self _ fun _ => LatentSeed.seedAt_mk _ _
  · refine le_trans ?_ (add_le_add le_rfl le_self_add)
    rw [Cslib.Probability.PMF.tsum_map_mul]
    have hpot := Cslib.Probability.PMF.tsum_mul_affine μ_u
      (fun θ' => (inEpochPotential U w (st.step V o).cap base (zOf θ') : ℝ≥0∞)) 1
      (((2 * migLinearFactor) *
        Nat.dist (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount : ℕ) : ℝ≥0∞)
    simp only [one_mul] at hpot
    simpa only [mkOut, resizablePotential, Nat.cast_add, hpot] using hcost

end StepCert

/-- An active step on `o` that migrates the epoch to capacity `targetCap U n`. -/
private structure MigratingStep {U : ℕ} (V w : ℕ) (st : EpochState U) (o : Dynamic.Op U) :
    Prop where
  peak_eq : stepExactPeakWords V w st.cap st.dict o =
    max (migratePeakWords U V w st.cap (Dictionary.dom st.dict).card)
      (inEpochPeakWords V w (targetCap U (Dictionary.dom st.dict).card)
        (Dictionary.dom st.dict).card st.dict o)
  cap_eq : (st.step V o).cap = targetCap U (Dictionary.dom st.dict).card
  init_eq : (st.step V o).initCount = (Dictionary.dom st.dict).card
  cap_ne : (st.step V o).cap ≠ st.cap
  dist_le : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount →
    (Dictionary.dom st.dict).card ≤ 2 * Nat.dist (Dictionary.dom st.dict).card st.initCount

/-- An active step on `o` that keeps the epoch. -/
private structure KeepingStep {U : ℕ} (V w : ℕ) (st : EpochState U) (o : Dynamic.Op U) : Prop where
  peak_eq : stepExactPeakWords V w st.cap st.dict o =
    inEpochPeakWords V w st.cap (Dictionary.dom st.dict).card st.dict o
  cap_eq : (st.step V o).cap = st.cap
  init_eq : (st.step V o).initCount = st.initCount

private theorem MigratingStep.insert {U V w : ℕ} {st : EpochState U} {u : Fin U} {v : ℕ}
    (hn0 : (Dictionary.dom st.dict).card ≠ 0)
    (hmig : (Dictionary.dom st.dict).card = st.cap ∧ st.cap < U) :
    MigratingStep V w st (.insert u v) := by
  refine ⟨?_, ?_, ?_, ?_, fun hanc => ?_⟩
  on_goal 5 => have hcap := hanc.2.1.trans (targetCap_eq_min U st.initCount); unfold Nat.dist; lia
  all_goals dsimp only [stepExactPeakWords, EpochState.step, nextEpochCap, nextEpochInit]
  all_goals rw [ite_eq_right hn0, ite_eq_left hmig]
  rw [targetCap_eq_min]; lia

private theorem MigratingStep.delete {U V w : ℕ} {st : EpochState U} {u : Fin U}
    (hn0 : (Dictionary.dom st.dict).card ≠ 0) (hn1 : (Dictionary.dom st.dict).card ≠ 1)
    (hmig : 4 * ((Dictionary.dom st.dict).card - 1) < st.cap) :
    MigratingStep V w st (.delete u) := by
  refine ⟨?_, ?_, ?_, ?_, fun hanc => ?_⟩
  on_goal 5 =>
    have hN_2ni : st.cap ≤ 2 * st.initCount :=
      (hanc.2.1.trans (targetCap_eq_min U st.initCount)).le.trans (min_le_left _ _)
    unfold Nat.dist; omega
  all_goals dsimp only [stepExactPeakWords, EpochState.step, nextEpochCap, nextEpochInit]
  all_goals rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_left hmig]
  rw [targetCap_eq_min]; lia

private theorem KeepingStep.insert {U V w : ℕ} {st : EpochState U} {u : Fin U} {v : ℕ}
    (hn0 : (Dictionary.dom st.dict).card ≠ 0)
    (hmig : ¬((Dictionary.dom st.dict).card = st.cap ∧ st.cap < U)) :
    KeepingStep V w st (.insert u v) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [stepExactPeakWords, EpochState.step, nextEpochCap, nextEpochInit, hn0, hmig,
      ↓reduceIte]

private theorem KeepingStep.delete {U V w : ℕ} {st : EpochState U} {u : Fin U}
    (hn0 : (Dictionary.dom st.dict).card ≠ 0) (hn1 : (Dictionary.dom st.dict).card ≠ 1)
    (hmig : ¬4 * ((Dictionary.dom st.dict).card - 1) < st.cap) :
    KeepingStep V w st (.delete u) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [stepExactPeakWords, EpochState.step, nextEpochCap, nextEpochInit, hn0, hn1, hmig,
      ↓reduceIte]

/-- Execute `migrateActiveCode` followed by `inEpochOpCode.rename epochEmb` when an active insert
or delete triggers single-address-space `1 · OPT` capacity migration. -/
private theorem exec_migrate_then_inEpoch {U V w base overhead : ℕ}
    {st : EpochState U} {ls : LatentSeed U} (o : Dynamic.Op U) {x₀ x : SData rResize}
    (hmig : MigratingStep V w st o) (hrep : EpochRep U V w base st ls x₀)
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hval : (Dynamic.spec U V U).valid st.dict o) (hn : 1 ≤ (Dictionary.dom st.dict).card)
    (ha : StepCert.RegAgree w o base x₀ x)
    (hfit_peak : Fits w (base + stepExactPeakWords V w st.cap st.dict o))
    (h_ov : overhead ≤ 25 := by decide) :
    StepCert U V w base st ls o x₀ overhead (.seq migrateActiveCode (inEpochOpCode.rename epochEmb))
      x := by
  obtain ⟨hx, hmem, hfr_eq, hbase, harg⟩ := ha
  obtain ⟨hpeak_eq, hst'_cap, hst'_init, hcap_ne, hdist_rel⟩ := hmig
  set n := (Dictionary.dom st.dict).card
  set N_new := targetCap U n
  have hfr : x.frontier = base + compactedEpochWords U V w st.cap n :=
    hfr_eq.trans hrep.compacted_rep.frontier_eq
  have hsplit := hmem ▸ hfr_eq ▸ hrep.active_split hn
  have hle_m : base + migratePeakWords U V w st.cap n ≤
      base + stepExactPeakWords V w st.cap st.dict o :=
    hpeak_eq ▸ Nat.add_le_add_left (le_max_left _ _) base
  have hle_in : base + inEpochPeakWords V w N_new n st.dict o ≤
      base + stepExactPeakWords V w st.cap st.dict o :=
    hpeak_eq ▸ Nat.add_le_add_left (le_max_right _ _) base
  have hev' : EpochValid U (Dictionary.dom (st.step V o).dict).card N_new :=
    hst'_cap ▸ (epochAnchorInv_step hrep.compacted_rep.pos_U hanc hval).1
  obtain ⟨zMid, T_mig, hex_mig, hmid_all, hcost_mig⟩ :=
    migrateActiveCode_codeExecDist hx hn hanc.1 hfr (hfit_peak.of_le hle_m) hsplit hbase
  obtain ⟨hn_le, _, hNU⟩ := epochValid_iff_capacity_bounds.mp hanc.1
  have hev_tc : EpochValid U n N_new := epochValid_targetCap (hn_le.trans hNU)
  choose zFin stepsOp hop_spec using fun θ_new : QuotHashSeed U N_new => by
    obtain ⟨hb, hzf, hsp, hb_reg, ht_eq, hu_eq, hv_eq, _⟩ := hmid_all θ_new
    exact inEpochOpCode_rename_active_exec o hb hn hev_tc ⟨hval, hev'⟩ hzf hsp hb_reg
      (harg.congr ht_eq hu_eq hv_eq) (hfit_peak.of_le hle_in)
  set μ_u := PMF.uniformOfFintype (QuotHashSeed U N_new)
  let extMid (y : SData rResize) : QuotHashSeed U N_new :=
    ReducedKWise.extractSeed (base + epochHdrWords) (qBits U N_new) (hashB N_new)
      (totalMicroBits N_new) 3 y.mem
  have hext_id (θ_new : QuotHashSeed U N_new) : extMid (zMid θ_new) = θ_new :=
    ReducedKWise.extractSeed_of_seedRep (hmid_all θ_new).2.2.1.hash_rep.2
  have hex_seq := CodeExecDist.seq_of_extractSeed (peakBound := fun _ => base +
    stepExactPeakWords V w st.cap st.dict o) extMid zFin (fun θ_new => (stepsOp θ_new : ℝ≥0∞))
    (hex_mig.mono_peak fun _ => hle_m)
    (Cslib.Probability.PMF.map_map_eq_self _ hext_id) fun y hy => by
      obtain ⟨θ_new, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      rw [hext_id θ_new]
      exact CodeExecDist.of_codeExecPeak ((hop_spec θ_new).1.mono_peak hle_in)
  obtain ⟨hn_N_new, _, hN_new_U⟩ := epochValid_iff_capacity_bounds.mp hev_tc
  have hop_expect :
      (∑' θ_new, μ_u θ_new * ((stepsOp θ_new : ℕ) : ℝ≥0∞)) +
        (∑' θ_new, μ_u θ_new * (inEpochPotential U w N_new base (zFin θ_new) : ℝ≥0∞)) ≤
      (∑' θ_new, μ_u θ_new * (inEpochPotential U w N_new base (zMid θ_new) : ℝ≥0∞)) +
        (inEpochCharge : ℝ≥0∞) := by
    rw [← tsum_add]; simp_rw [← mul_add]
    refine (tsum_mul_le_of_le μ_u (B := inEpochBaseCharge) (c := 12 * inEpochFactor)
      (g := fun θ_new => inEpochPotential U w N_new base (zMid θ_new)) (fun θ_new _ => ?_)
      (tsum_uniform_probeExcess_reducedPolyHash_le_five hN_new_U (Dictionary.dom st.dict) (opKey o)
        (Finset.card_erase_le.trans hn_N_new))).trans_eq (by unfold inEpochCharge; push_cast; ring)
    have hc := (Nat.cast_le (α := ℝ≥0∞)).mpr (hop_spec θ_new).2.2.2.2.2.2.2
    push_cast at hc; exact hc.trans_eq (add_assoc _ _ _)
  refine .of_uniform hst'_cap hcap_ne hev' hex_seq (fun θ_new => ?_) ?_
  · obtain ⟨_, hdec, hzb, hzf, hsp_fin, hzb_reg, hbel_fin, _⟩ := hop_spec θ_new
    exact ⟨hzb, hzf, hst'_init ▸ hsp_fin, hzb_reg, hdec, fun addr haddr =>
      (hbel_fin addr haddr).trans (((hmid_all θ_new).2.2.2.2.2.2.2 addr haddr).trans
        (congrFun hmem addr))⟩
  · have hmig_le_pot : ((migLinearFactor * n : ℕ) : ℝ≥0∞) ≤
        (resizablePotential U w st.cap n st.initCount base x₀ : ℝ≥0∞) :=
      Nat.cast_le.mpr <| ((Nat.mul_le_mul_left _ (hdist_rel hanc)).trans_eq (by ring)).trans
        (Nat.le_add_left _ _)
    set d := Nat.dist (Dictionary.dom (st.step V o).dict).card (st.step V o).initCount
    have hrem_le : (overhead : ℝ≥0∞) + (inEpochCharge : ℝ≥0∞) +
        (((2 * migLinearFactor) * d : ℕ) : ℝ≥0∞) ≤ (resizableBaseCharge : ℝ≥0∞) := by
      have hd : d ≤ 1 := by
        dsimp only [d]; rw [hst'_init, Nat.dist_comm]; exact card_dom_step_dist_le_one V st.dict o
      have hmul : (2 * migLinearFactor) * d ≤ 2 * migLinearFactor := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * migLinearFactor) hd
      exact_mod_cast (by wram_omega :
        overhead + inEpochCharge + (2 * migLinearFactor) * d ≤ resizableBaseCharge)
    set E_mid := ∑' θ_new, μ_u θ_new * (inEpochPotential U w N_new base (zMid θ_new) : ℝ≥0∞)
    set E_op := ∑' θ_new, μ_u θ_new * ((stepsOp θ_new : ℕ) : ℝ≥0∞)
    set E_fin := ∑' θ_new, μ_u θ_new * (inEpochPotential U w N_new base (zFin θ_new) : ℝ≥0∞)
    set D : ℝ≥0∞ := (((2 * migLinearFactor) * d : ℕ) : ℝ≥0∞)
    calc ((overhead : ℝ≥0∞) + (T_mig + E_op)) + (E_fin + D)
        = T_mig + (E_op + E_fin) + ((overhead : ℝ≥0∞) + D) := by ring
      _ ≤ T_mig + (E_mid + (inEpochCharge : ℝ≥0∞)) + ((overhead : ℝ≥0∞) + D) := by
          gcongr T_mig + ?_ + _
      _ = (T_mig + E_mid) + ((overhead : ℝ≥0∞) + (inEpochCharge : ℝ≥0∞) + D) := by ring
      _ ≤ _ := add_le_add (hcost_mig.trans hmig_le_pot) hrem_le

/-- An active step that keeps the epoch runs `inEpochOpCode.rename epochEmb` from a state `x` that
differs from the entry state `x₀` only in its registers. -/
private theorem StepCert.inEpoch {U V w base overhead : ℕ}
    {st : EpochState U} {ls : LatentSeed U} (o : Dynamic.Op U) {x₀ x : SData rResize}
    (hkeep : KeepingStep V w st o) (hrep : EpochRep U V w base st ls x₀)
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hval : (Dynamic.spec U V U).valid st.dict o) (hn : 0 < (Dictionary.dom st.dict).card)
    (ha : StepCert.RegAgree w o base x₀ x)
    (hfit_peak : Fits w (base + stepExactPeakWords V w st.cap st.dict o))
    (h_ov : overhead ≤ 25 := by decide) :
    StepCert U V w base st ls o x₀ overhead (inEpochOpCode.rename epochEmb) x := by
  obtain ⟨hx, hmem, hfr_eq, hbase, harg⟩ := ha
  obtain ⟨hpeak_eq, hcap_same, hinit_same⟩ := hkeep
  have hev' : EpochValid U (Dictionary.dom (st.step V o).dict).card st.cap :=
    hcap_same ▸ (epochAnchorInv_step hrep.compacted_rep.pos_U hanc hval).1
  obtain ⟨z, stepsOp, hex, hdec, hzb, hzf, hsplit_z, hz_base, hbel_z, hcost⟩ :=
    inEpochOpCode_rename_active_exec o hx hn hanc.1 ⟨hval, hev'⟩
      (hfr_eq.trans hrep.compacted_rep.frontier_eq) (hmem ▸ hfr_eq ▸ hrep.active_split hn)
      hbase harg (hpeak_eq ▸ hfit_peak)
  refine .of_pure
    ⟨ls, z, ((Dynamic.spec U V U).stepFn st.dict o).2⟩ (by rwa [hpeak_eq])
    ⟨hrep.cap_eq.trans hcap_same.symm,
      by rw [hcap_same, hinit_same]; exact compactedRep_of_split hzb hzf hev' hsplit_z,
      hz_base, fun _ => by rw [hcap_same, hinit_same]; exact hsplit_z⟩
    rfl hdec (fun addr haddr => (hbel_z addr haddr).trans (congrFun hmem addr))
    (fun _ => ⟨hcap_same, hn, rfl⟩) ?_
  rw [hcap_same, hinit_same, ite_eq_left hn]
  dsimp only
  have hd_step : Nat.dist (Dictionary.dom (st.step V o).dict).card st.initCount ≤
      Nat.dist (Dictionary.dom st.dict).card st.initCount + 1 :=
    (Nat.dist.triangle_inequality _ (Dictionary.dom st.dict).card st.initCount).trans (by
      rw [Nat.dist_comm _ (Dictionary.dom st.dict).card, Nat.add_comm _ 1]
      exact Nat.add_le_add_right (card_dom_step_dist_le_one V st.dict o) _)
  have hd_mul : (2 * migLinearFactor) *
      Nat.dist (Dictionary.dom (st.step V o).dict).card st.initCount ≤
      (2 * migLinearFactor) * Nat.dist (Dictionary.dom st.dict).card st.initCount +
        2 * migLinearFactor :=
    (Nat.mul_le_mul_left _ hd_step).trans_eq (by ring)
  have hpot_x : inEpochPotential U w st.cap base x = inEpochPotential U w st.cap base x₀ := by
    unfold inEpochPotential; rw [hmem]
  wram_omega

/-- **Pointwise Distributional Step Certificate (`resizableOpCode_step_pointwise`):**
From any state `(ls, x)` satisfying `EpochRep U V w base st ls x` and `resizableArgMatch o x.regs`,
`resizableOpCode` executes under `CodeExecDist` within `base + stepExactPeakWords`,
establishes `EpochRep` for `st' = st.step V o`, either resamples a uniform `QuotHashSeed U st'.cap`
or preserves `ls` identically, and satisfies the potential-amortized bound with `probeExcess`. -/
theorem resizableOpCode_step_pointwise {U V w base : ℕ}
    {st : EpochState U} {ls : LatentSeed U} (o : Dynamic.Op U) {x : SData rResize}
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hrep : EpochRep U V w base st ls x)
    (hval : (Dynamic.spec U V U).valid st.dict o)
    (harg : resizableArgMatch o x.regs)
    (hfit_peak : Fits w (base + stepExactPeakWords V w st.cap st.dict o)) :
    let n := (Dictionary.dom st.dict).card
    let st' := st.step V o
    let n' := (Dictionary.dom st'.dict).card
    let L_peak := base + stepExactPeakWords V w st.cap st.dict o
    let θ := ls.seedAt st.cap
    ∃ (μ_out : PMF (StepOutcome (LatentSeed U) o.Result (SData rResize))) (T_out : ℝ≥0∞),
      CodeExecDist w resizableOpCode x (fun _ => L_peak) T_out
        (μ_out.map StepOutcome.data) ∧
      (∀ q ∈ μ_out.support,
        EpochRep U V w base st' q.latent q.data ∧
        q.result = ((Dynamic.spec U V U).stepFn st.dict o).2 ∧
        resizableDecode o q.data.regs = some q.result ∧
        (∀ addr < base, q.data.mem addr = x.mem addr)) ∧
      (0 < n' →
        if st'.cap = st.cap then
          0 < n ∧ μ_out.map (fun q => q.latent.seedAt st.cap) = PMF.pure θ
        else
          μ_out.map (fun q => q.latent.seedAt st'.cap) =
            PMF.uniformOfFintype (QuotHashSeed U st'.cap)) ∧
      T_out + (∑' q, μ_out q *
          (resizablePotential U w st'.cap n' st'.initCount base q.data : ℝ≥0∞)) ≤
        (resizablePotential U w st.cap n st.initCount base x : ℝ≥0∞) +
          ((resizableBaseCharge : ℝ≥0∞) +
            if 0 < n then
              (12 * inEpochFactor : ℝ≥0∞) *
                (probeExcess st.cap (qStage1 U st.cap θ.top) (polyStage2 U st.cap) θ.bot
                  (Dictionary.dom st.dict) (opKey o) : ℝ≥0∞)
            else 0) := by
  suffices h : StepCert U V w base st ls o x 0 resizableOpCode x by
    obtain ⟨μ, T, hex, hout, hseed, hcost⟩ := h
    exact ⟨μ, T, hex, hout, hseed, by simpa only [Nat.cast_zero, zero_add] using hcost⟩
  set n := (Dictionary.dom st.dict).card with hn_def
  set L_peak := base + stepExactPeakWords V w st.cap st.dict o
  have hx : SingleBounded w x := hrep.compacted_rep.bounded
  have hfr : x.frontier = base + compactedEpochWords U V w st.cap n :=
    hrep.compacted_rep.frontier_eq
  have hhdr : RootHeaderValid U V w st.cap n st.initCount base x.mem :=
    hrep.compacted_rep.root_hdr
  have h8 := eight_le_compactedEpochWords U V w st.cap n
  have hfit6 : Fits w 6 := hx.frontier_fits.of_le (by rw [hfr]; omega)
  have hN0_of : n = 0 → st.cap = 0 := fun hn0 => (hanc.1.resolve_right (by omega)).2
  have hL_x : x.frontier ≤ L_peak := by
    have hmig (hn0 : n ≠ 0) :
        compactedEpochWords U V w st.cap n ≤ migratePeakWords U V w st.cap n := by
      have := le_max_left (compactedItemWords U V w st.cap n)
        (compactedItemWords U V w (targetCap U n) n)
      simp only [compactedEpochWords, ite_eq_right hn0]
      wram_omega
    rw [hfr]
    refine Nat.add_le_add_left ?_ base
    cases o <;> dsimp only [stepExactPeakWords]
    · exact compactedEpochWords_mono (le_max_left _ _)
    · split_ifs with hn0 hm
      · rw [hN0_of hn0, show n = 0 from hn0]; exact eight_le_compactedEpochWords U V w _ 1
      · exact (hmig hn0).trans (le_max_left _ _)
      · exact compactedEpochWords_mono (le_max_left _ _)
    · split_ifs with hn0 hn1 hm
      · rw [hN0_of hn0, show n = 0 from hn0]
      · rw [show n = 1 from hn1]
      · exact (hmig hn0).trans (le_max_left _ _)
      · exact compactedEpochWords_mono (le_max_left _ _)
  -- Prefix: `loadAtOffCode mBase mCnt mCur 6; mZero := 0; mOne := 1` (5 steps)
  have ha₀ : StepCert.RegAgree w o base x x := ⟨hx, rfl, rfl, hrep.base_reg_eq, harg⟩
  refine .loadAtOff ha₀ hL_x hfit6 (by rw [hfr]; omega) hhdr.hdr_n fun ha₁ =>
    .const ha₁ hL_x (fits_zero w) fun ha₁' =>
    .const ha₁' hL_x (hfit6.of_le (by decide)) fun ha₂ => ?_
  set x₂ := (((x.set mCur (base + 6)).set mCnt n).set mZero 0).set mOne 1
  obtain ⟨hx₂_cnt, hx₂_z, hx₂_o⟩ : x₂.regs mCnt = n ∧ x₂.regs mZero = 0 ∧ x₂.regs mOne = 1 := by
    simp only [x₂, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte, and_self]
  by_cases hn0 : n = 0
  · refine .branch_pos (holds_eq_iff.mpr (by rw [hx₂_cnt, hx₂_z, hn0])) ?_
    have hN0 := hN0_of hn0
    have hinit0 : st.initCount = 0 := hanc.2.2.1.mp hn0
    have hs_emp : st.dict = Dictionary.empty U := dict_eq_empty_of_card_zero hn0
    have hfr8 : x.frontier = base + 8 := by
      rw [hfr, hN0, hn0]; unfold compactedEpochWords rootHdrWords; simp only [ite_true]
    have hhdr0 : RootHeaderValid U V w 0 0 0 base x.mem := by
      simpa only [hN0, hn0, hinit0] using hhdr
    refine .dispatchOp ha₂.arg hx₂_z hx₂_o ?_ ?_ ?_
    · rintro u rfl
      refine .const ha₂ hL_x (fits_zero w) fun ha₃ =>
        .of_empty ⟨ls, _, none⟩ (SingleExec.const hL_x (fits_zero w))
          hs_emp hN0 hinit0
          (hrep.cap_eq.trans hN0) (compactedRep_empty (ha₃.bounded.set (fits_zero w)) hfr8 hhdr0)
          (ha₃.set (fits_zero w)).base_eq (by change none = st.dict u; rw [hs_emp]; rfl)
          (by simp only [resizableDecode, decode, Function.comp_apply, AddressSpace.Data.set_regs,
                Function.update_apply, epochEmb_rOutTag, mReg_inj, Fin.reduceEq, ↓reduceIte])
          (fun _ _ => rfl) (by wram_omega)
    · rintro u v rfl
      have hle_ins : base + compactedEpochWords U V w (targetCap U 1) 1 ≤ L_peak := by
        simp only [L_peak, stepExactPeakWords, ← hn_def, hn0, ↓reduceIte, le_rfl]
      obtain ⟨-, harg_u, harg_v⟩ := ha₂.arg
      obtain ⟨zOf, T_init, hex_init, hinit_all, hcost_init⟩ :=
        initFirstEpochCode_codeExecDist u v ha₂.bounded hfr8 hhdr0 hval.2
          (hfit_peak.of_le hle_ins) ha₂.base_eq harg_u harg_v
      obtain ⟨hst'_cap, hst'_init⟩ : (st.step V (.insert u v)).cap = targetCap U 1 ∧
          (st.step V (.insert u v)).initCount = 1 := by
        simp only [EpochState.step, nextEpochCap, nextEpochInit, ← hn_def, hn0, ↓reduceIte,
          and_self]
      have hn'1 : (Dictionary.dom (st.step V (.insert u v)).dict).card = 1 :=
        card_dom_insert_of_card_zero hn0 u v
      refine .of_uniform hst'_cap
        (by rw [hst'_cap, hN0, targetCap_eq_min]; have := hhdr.pos_U; omega)
        (by
          rw [hn'1]
          exact epochValid_targetCap hhdr.pos_U)
        (hex_init.mono_peak fun () => hle_ins)
        (fun θ' => by
          obtain ⟨hzb, hzf, hsp, hzb_reg, hbel⟩ := hinit_all θ'
          exact ⟨hzb, hn'1.symm ▸ hzf,
            by rw [hst'_init, hn'1]
               dsimp only [EpochState.step, Dynamic.spec, StateTransitionSpec.stepFn, Dynamic.step]
               rw [hs_emp]; exact hsp, hzb_reg, rfl, hbel⟩) ?_
      rw [hn'1, hst'_init, Nat.dist_self, Nat.mul_zero, Nat.cast_zero, add_zero, hN0, ← hn_def, hn0,
        hinit0, resizablePotential_zero, Nat.cast_zero, zero_add (resizableBaseCharge : ℝ≥0∞)]
      have hk : ((0 + 3 + 1 + 1 + 1 + 3 : ℕ) : ℝ≥0∞) ≤ 10 := by norm_num
      exact le_of_eq_of_le (by ring) ((add_le_add hcost_init hk).trans
        (by exact_mod_cast (by wram_omega : initFirstCharge + 10 ≤ resizableBaseCharge)))
    · rintro u rfl
      exact .of_empty ⟨ls, _, ()⟩
        (SingleExec.copy (d := mZero) (s := mZero) hL_x)
        (by dsimp only [EpochState.step, Dynamic.spec, StateTransitionSpec.stepFn, Dynamic.step]
            rw [hs_emp]; exact Function.update_eq_self_iff.mpr rfl)
        (by simp only [EpochState.step, nextEpochCap, ← hn_def, hn0, ↓reduceIte])
        (by simp only [EpochState.step, nextEpochInit, ← hn_def, hn0, ↓reduceIte])
        (hrep.cap_eq.trans hN0)
        (compactedRep_empty (ha₂.bounded.set (ha₂.bounded.regs_fits mZero)) hfr8 hhdr0)
        (ha₂.set (ha₂.bounded.regs_fits mZero)).base_eq
        rfl rfl (fun _ _ => rfl) (by wram_omega)
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    refine .branch_neg
        (mt holds_eq_iff.mp (by rw [hx₂_cnt, hx₂_z]; exact hn0)) <|
      .dispatchOp ha₂.arg hx₂_z hx₂_o ?_ ?_ ?_
    · rintro u rfl
      exact .inEpoch (.query u) ⟨rfl, rfl, rfl⟩ hrep hanc hval hn_pos ha₂ hfit_peak
    · rintro u v rfl
      refine .loadAtOff ha₂ hL_x (hfit6.of_le (by decide)) (by rw [hfr]; omega) hhdr.hdr_N
          fun ha₃ =>
        .loadAtOff ha₃ hL_x (fits_zero w) (by rw [hfr]; omega) hhdr.hdr_U fun ha₄ => ?_
      set x₄ := (((x₂.set mCur (base + 5)).set mNNew st.cap).set mCur (base + 0)).set mTmpA (U - 1)
      obtain ⟨hcnt4, hnn4, hu14⟩ :
          x₄.regs mCnt = n ∧ x₄.regs mNNew = st.cap ∧ x₄.regs mTmpA = U - 1 := by
        simp only [x₄, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte, hx₂_cnt, and_self]
      by_cases hmig : n = st.cap ∧ st.cap < U
      · exact .branch_pos (holds_eq_iff.mpr (by rw [hcnt4, hnn4, hmig.1])) <|
          .branch_neg (mt holds_lt_iff.mp (by rw [hu14, hnn4]; omega)) <|
          exec_migrate_then_inEpoch (.insert u v) (.insert hn0 hmig) hrep hanc hval hn_pos ha₄
            hfit_peak
      · have hleaf (k : ℕ) (hk : k ≤ 25 := by decide) :=
          StepCert.inEpoch (overhead := k) (.insert u v) (.insert hn0 hmig) hrep hanc hval hn_pos
            ha₄ hfit_peak hk
        by_cases hn_eq : n = st.cap
        · exact .branch_pos (holds_eq_iff.mpr (by rw [hcnt4, hnn4, hn_eq])) <|
            .branch_pos (holds_lt_iff.mpr (by rw [hu14, hnn4]; omega)) <|
            hleaf _
        · exact .branch_neg
              (mt holds_eq_iff.mp (by rw [hcnt4, hnn4]; exact hn_eq)) <|
            hleaf _
    · rintro u rfl
      by_cases hn1 : n = 1
      · refine .branch_pos (holds_eq_iff.mpr (by rw [hx₂_cnt, hx₂_o, hn1])) ?_
        have hpeak_d1 : base + stepExactPeakWords V w st.cap st.dict (.delete u) = x.frontier := by
          dsimp only [stepExactPeakWords]
          rw [← hn_def, ite_eq_right hn0, ite_eq_left hn1, hfr, hn1]
        obtain ⟨z, steps_d1, hex_d1, hzb, hz_base, hbel_z, hd1_cases⟩ :=
          deleteLastOneCode_exec u ha₂.bounded (hn1 ▸ hanc.1)
            (by change x.frontier = _; rw [hfr, hn1])
            (by rw [← hn1]; exact hrep.active_split hn_pos) ha₂.base_eq ha₂.arg.2
        replace hex_d1 := hpeak_d1.symm ▸ hex_d1
        have hle_b_nat : 12 + steps_d1 ≤ resizableBaseCharge := by
          have : steps_d1 ≤ deleteLastOneCharge := by
            split_ifs at hd1_cases <;> [exact hd1_cases.2.2; exact hd1_cases.2.2.2.2]
          wram_omega
        by_cases hsome : (st.dict u).isSome
        · rw [ite_eq_left hsome] at hd1_cases
          have hst0 : (st.step V (.delete u)).cap = 0 ∧ (st.step V (.delete u)).initCount = 0 := by
            simp only [EpochState.step, nextEpochCap, nextEpochInit, ← hn_def, hn1, hsome,
              ↓reduceIte, ite_self, and_self]
          exact .of_empty ⟨LatentSeed.empty U, z, ()⟩
            hex_d1 hd1_cases.1 hst0.1 hst0.2
            rfl hd1_cases.2.1 hz_base rfl rfl hbel_z hle_b_nat
        · rw [ite_eq_right hsome] at hd1_cases
          obtain ⟨hs_same, hzf_same, hsplit_z, hpot_eq, _⟩ := hd1_cases
          have hst'_eq : st.step V (.delete u) = st := by
            cases st; dsimp only [EpochState.step, nextEpochCap, nextEpochInit]
            rw [← hn_def, ite_eq_right hn0, ite_eq_left hn1, ite_eq_right hsome,
              ite_eq_right hn0, ite_eq_left hn1, ite_eq_right hsome]
            exact congrArg (EpochState.mk · _ _) hs_same
          let h1 : 1 = (Dictionary.dom st.dict).card := (hn_def.symm.trans hn1).symm
          refine .of_pure ⟨ls, z, ()⟩ hex_d1
            (hst'_eq.symm ▸ ⟨hrep.cap_eq,
              h1 ▸ compactedRep_of_split hzb hzf_same (hn1 ▸ hanc.1) hsplit_z,
              hz_base, fun _ => h1 ▸ hsplit_z⟩) rfl rfl hbel_z
            (fun _ => ⟨congrArg EpochState.cap hst'_eq, hn_pos, rfl⟩) ?_
          rw [hst'_eq]
          change inEpochPotential U w st.cap base z = inEpochPotential U w st.cap base x at hpot_eq
          wram_omega
      · refine .branch_neg
            (mt holds_eq_iff.mp (by rw [hx₂_cnt, hx₂_o]; exact hn1)) ?_
        obtain ⟨-, hn_le_cap, -, hcap_le_U⟩ := hanc.1.resolve_left fun h => hn0 h.1
        refine .loadAtOff ha₂ hL_x (hfit6.of_le (by decide)) (by rw [hfr]; omega) hhdr.hdr_N
            fun ha₃ =>
          .exactBin ha₃ hL_x (v := n - 1)
            (by simp only [BinOp.evalExact, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte,
                  hx₂_cnt, hx₂_o, show 1 ≤ n by omega])
            (hhdr.fits_U.of_le (by omega)) fun ha₄ =>
          .exactBin ha₄ hL_x (v := st.cap - 1)
            (by simp only [BinOp.evalExact, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte,
                  hx₂_o, show 1 ≤ st.cap by omega])
            (hhdr.fits_U.of_le (by omega)) fun ha₅ =>
          .const ha₅ hL_x (hfit6.of_le (by decide)) fun ha₆ =>
          .exactBin ha₆ hL_x (v := (st.cap - 1) / 4)
            (by simp only [BinOp.evalExact, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte,
                  Nat.shiftRight_eq_div_pow, Nat.reducePow])
            (hhdr.fits_U.of_le (by omega)) fun ha₇ => ?_
        set x₇ := (((((x₂.set mCur (base + 5)).set mNNew st.cap).set
          mTmpA (n - 1)).set mTmpB (st.cap - 1)).set mCur 2).set mTmpB ((st.cap - 1) / 4)
        obtain ⟨hta7, htb7⟩ : x₇.regs mTmpA = n - 1 ∧ x₇.regs mTmpB = (st.cap - 1) / 4 := by
          simp only [x₇, StepCert.set_regs_mReg, Fin.reduceEq, ↓reduceIte, and_self]
        by_cases hmig : 4 * (n - 1) < st.cap
        · exact .branch_neg
              (mt holds_lt_iff.mp (by rw [htb7, hta7]; omega)) <|
            exec_migrate_then_inEpoch (.delete u) (.delete hn0 hn1 hmig) hrep hanc hval hn_pos
              ha₇ hfit_peak
        · exact .branch_pos (holds_lt_iff.mpr (by rw [htb7, hta7]; omega)) <|
            .inEpoch (.delete u) (.delete hn0 hn1 hmig) hrep hanc hval hn_pos ha₇ hfit_peak

/-! ## Section 5: Three-Address-Space Wrapper and Multi-Step Expected Amortized Execution -/

private noncomputable def resizableInputWrapper :
    AddressSpace.Code (ThreeAddressSpaceSig (.readWrite .full)) .exact rResize :=
  .seq (.op (.load mTag .input mCur)) <|
  .seq (.seq (.op (.const mCur 1)) (.op (.load mArgU .input mCur)))
       (.seq (.op (.const mCur 2)) (.op (.load mArgV .input mCur)))

private noncomputable def resizableOutputWrapper :
    AddressSpace.Code (ThreeAddressSpaceSig (.readWrite .full)) .exact rResize :=
  .seq (.seq (.op (.const mCur 0)) (.op (.store .output rfl mCur mOutTag)))
       (.seq (.op (.const mCur 1)) (.op (.store .output rfl mCur mOutVal)))

/-- Three-address-space wrapper embedding `resizableOpCode` on port `.state`, loading
`(mTag, mArgU, mArgV)` from `.input[0..2]` (`5` instructions, relying on `mCur = 0` at entry) and
storing `(mOutTag, mOutVal)` to `.output[0..1]` (`4` instructions). -/
noncomputable def resizableAddressSpaceOpCode :
    AddressSpace.Code (ThreeAddressSpaceSig (.readWrite .full)) .exact rResize :=
  .seq resizableInputWrapper <|
  .seq (resizableOpCode.mapPort (fun () => .state) (fun () => le_rfl))
       resizableOutputWrapper

/-- `resizableAddressSpaceOpCode` does not inspect the ambient word width `w`. -/
theorem not_readsWidth_resizableAddressSpaceOpCode : ¬resizableAddressSpaceOpCode.ReadsWidth := by
  simp [resizableAddressSpaceOpCode, resizableInputWrapper, resizableOutputWrapper,
    AddressSpace.Op.ReadsWidth, AddressSpace.Code.readsWidth_mapPort,
    not_readsWidth_resizableOpCode]

private noncomputable def outBankOf (w : ℕ) (y : SData rResize) : WordRAM.AddressSpace :=
  ⟨w, 2, Function.update (Function.update (fun _ => 0) 0 (y.regs mOutTag)) 1 (y.regs mOutVal)⟩

private noncomputable def outStoreOf (w : ℕ) (inp : WordRAM.AddressSpace) (y : SData rResize) :
    AddressSpaceStore ThreeAddressSpacePort :=
  threeAddressSpaceStore (y.addressSpaces ()) inp (outBankOf w y)

private theorem addressSpaceDecode_outBankOf {U : ℕ} (w : ℕ) (o : Dynamic.Op U)
    (y : SData rResize) :
    addressSpaceDecode o (outBankOf w y) = resizableDecode o y.regs := by
  cases o with
  | query u =>
    simp [addressSpaceDecode, outBankOf, WordRAM.AddressSpace.read?, resizableDecode, decode]
  | insert | delete => rfl

private theorem peakSeq {w n₁ n₂ : ℕ}
    {c₁ c₂ : AddressSpace.Code (ThreeAddressSpaceSig (.readWrite .full)) .exact rResize}
    {x y z : AddressSpace.Data ThreeAddressSpacePort rResize} {peak : ThreeAddressSpacePort → ℕ}
    (h₁ : CodeExecPeak w c₁ x (fun u pk => u = y ∧ ∀ p, pk p ≤ peak p) n₁)
    (h₂ : CodeExecPeak w c₂ y (fun u pk => u = z ∧ ∀ p, pk p ≤ peak p) n₂) :
    CodeExecPeak w (.seq c₁ c₂) x (fun u pk => u = z ∧ ∀ p, pk p ≤ peak p) (n₁ + n₂) :=
  h₁.seq fun _ _ ⟨hu, hp₁⟩ => (hu ▸ h₂).mono (fun _ _ ⟨hz, hp₂⟩ =>
    ⟨hz, fun p => max_le (hp₁ p) (hp₂ p)⟩) le_rfl

private theorem constThenOpPeak {w : ℕ} {x x' : AddressSpace.Data ThreeAddressSpacePort rResize}
    {peak : ThreeAddressSpacePort → ℕ} {idx : ℕ}
    {op₂ : AddressSpace.Op (ThreeAddressSpaceSig (.readWrite .full)) .exact rResize}
    (hfr : ∀ p, (x.addressSpaces p).frontier ≤ peak p)
    (hfr' : ∀ p, (x'.addressSpaces p).frontier ≤ peak p) (hidx : Fits w idx)
    (heval : op₂.eval w (x.set mCur idx) = some x') :
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact) w
      (.seq (.op (.const mCur idx)) (.op op₂)) x (fun z pk => z = x' ∧ ∀ p, pk p ≤ peak p) 2 :=
  peakSeq (.op (y := x.set mCur idx)
      (by simp only [AddressSpace.Op.eval, AddressSpace.Data.put, hidx, ↓reduceIte])
    ⟨rfl, fun p => max_le (hfr p) (hfr p)⟩) (.op heval ⟨rfl, fun p => max_le (hfr p) (hfr' p)⟩)

private theorem loadInputPeak {w : ℕ} {x : AddressSpace.Data ThreeAddressSpacePort rResize}
    {peak : ThreeAddressSpacePort → ℕ} {dst : Fin rResize} {idx val : ℕ}
    (hfr : ∀ p, (x.addressSpaces p).frontier ≤ peak p) (hidx : Fits w idx) (hval : Fits w val)
    (hrd : (x.addressSpaces .input).read? idx = some val) :
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact) w
      (.seq (.op (.const mCur idx)) (.op (.load dst .input mCur))) x
      (fun z pk => z = (x.set mCur idx).set dst val ∧ ∀ p, pk p ≤ peak p) 2 :=
  constThenOpPeak hfr hfr hidx (by
    simp only [AddressSpace.Op.eval, AddressSpace.Data.set, Function.update_self, hrd,
      Option.bind_some, AddressSpace.Data.put, hval, ↓reduceIte])

private theorem threeAddressSpaceStore_frontier_le (st inp out : WordRAM.AddressSpace)
    {L_peak outF : ℕ} (hfr : st.frontier ≤ L_peak) (ho : out.frontier ≤ outF) :
    ∀ p, (threeAddressSpaceStore st inp out p).frontier ≤
      threeAddressSpacePeak L_peak inp.frontier outF p := by
  rintro (⟨⟩ | ⟨⟩ | ⟨⟩)
  exacts [hfr, le_rfl, ho]

private theorem update_threeAddressSpaceStore_output (s i o o' : WordRAM.AddressSpace) :
    Function.update (threeAddressSpaceStore s i o) .output o' = threeAddressSpaceStore s i o' :=
  funext fun p => by
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact Function.update_of_ne (fun h : ThreeAddressSpacePort.state = .output => nomatch h) ..
    · exact Function.update_of_ne (fun h : ThreeAddressSpacePort.input = .output => nomatch h) ..
    · exact Function.update_self ..

private theorem storeOutputPeak {w : ℕ} {regs : Fin rResize → ℕ}
    {st inp out out' : WordRAM.AddressSpace} {peak : ThreeAddressSpacePort → ℕ}
    {src : Fin rResize} {idx : ℕ}
    (hfr : ∀ p, (threeAddressSpaceStore st inp out p).frontier ≤ peak p)
    (hidx : Fits w idx) (hsrc : src ≠ mCur) (hwr : out.write? idx (regs src) = some out') :
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact) w
      (.seq (.op (.const mCur idx)) (.op (.store .output rfl mCur src)))
      ⟨regs, threeAddressSpaceStore st inp out⟩
      (fun z pk => z = ⟨Function.update regs mCur idx, threeAddressSpaceStore st inp out'⟩ ∧
        ∀ p, pk p ≤ peak p) 2 :=
  constThenOpPeak hfr (by
    obtain ⟨_, _, rfl⟩ := WordRAM.AddressSpace.write?_eq_some.mp hwr
    rintro (⟨⟩ | ⟨⟩ | ⟨⟩)
    exacts [hfr .state, hfr .input, hfr .output]) hidx (by
    simp only [AddressSpace.Op.eval, AddressSpace.Data.set, AddressSpace.Data.setAddressSpace,
      Function.update_self, Function.update_of_ne hsrc, threeAddressSpaceStore, packDSStore, hwr,
      Option.map_some]
    exact congrArg some (AddressSpace.Data.ext rfl
      (update_threeAddressSpaceStore_output st inp out out')))

private noncomputable def loadedRegs (words : List ℕ) : Fin rResize → ℕ :=
  (((((fun _ => 0 : Fin rResize → ℕ)
    |> (Function.update · mTag (words.getD 0 0)))
    |> (Function.update · mCur 1))
    |> (Function.update · mArgU (words.getD 1 0)))
    |> (Function.update · mCur 2))
    |> (Function.update · mArgV (words.getD 2 0))

private theorem resizableInputWrapper_exec {w L_peak : ℕ} {stBank : WordRAM.AddressSpace}
    {words : List ℕ} (hlen : words.length = 3)
    (hfr : stBank.frontier ≤ L_peak) (hw2 : Fits w 2) (hfits : ∀ x ∈ words, Fits w x) :
    let inp := WordRAM.AddressSpace.ofList w words
    let baseStore := callStore stBank inp w 2
    CodeExecDist w resizableInputWrapper (.init baseStore)
      (threeAddressSpacePeak L_peak inp.frontier 2) (5 : ℕ)
      (PMF.pure ((⟨loadedRegs words, fun () => stBank⟩ : SData rResize).embedPort
        (fun () => .state) baseStore)) := by
  intro inp baseStore
  have hpk := threeAddressSpaceStore_frontier_le stBank inp (zeroAddressSpace w 2) hfr le_rfl
  have hrd (i : ℕ) (hi : i < 3) : inp.read? i = some (words.getD i 0) := by
    simp [inp, WordRAM.AddressSpace.ofList, WordRAM.AddressSpace.read?, hlen, hi]
  have hget (i : ℕ) : Fits w (words.getD i 0) :=
    ((WordRAM.AddressSpace.bounded_ofList_iff (width := w)).mpr hfits).mem_fits i
  have step (regs) (dst : Fin rResize) (i : ℕ) (hi : i < 3) :=
    loadInputPeak (w := w) (x := ⟨regs, baseStore⟩) (dst := dst) hpk (by fits) (hget i) (hrd i hi)
  exact .of_codeExecPeak ((peakSeq (.op (y := (AddressSpace.Data.init baseStore).set mTag
      (words.getD 0 0)) (by simp only [AddressSpace.Op.eval, AddressSpace.Data.init, baseStore,
        callStore, threeAddressSpaceStore, packDSStore, hrd 0 (by decide), Option.bind_some,
        AddressSpace.Data.put, hget 0, ↓reduceIte, AddressSpace.Data.set])
      ⟨rfl, fun p => max_le (hpk p) (hpk p)⟩)
    (peakSeq (step _ mArgU 1 (by decide)) (step _ mArgV 2 (by decide)))).mono
    (fun _ _ ⟨hz, hp⟩ => ⟨hz.trans (AddressSpace.Data.ext rfl (embedStore_callStore ..).symm), hp⟩)
    le_rfl)

private theorem resizableOutputWrapper_exec {w L_peak : ℕ} {stBank inp : WordRAM.AddressSpace}
    {y : SData rResize} (hw2 : Fits w 2) (hyb : SingleBounded w y) (hfr : y.frontier ≤ L_peak) :
    CodeExecDist w resizableOutputWrapper
      (y.embedPort (fun () => .state) (callStore stBank inp w 2))
      (threeAddressSpacePeak L_peak inp.frontier 2) (4 : ℕ)
      (PMF.pure ⟨Function.update y.regs mCur 1, outStoreOf w inp y⟩) := by
  let out1 : WordRAM.AddressSpace := ⟨w, 2, Function.update (fun _ => 0) 0 (y.regs mOutTag)⟩
  have s0 := storeOutputPeak (regs := y.regs) (src := mOutTag)
    (threeAddressSpaceStore_frontier_le (y.addressSpaces ()) inp (zeroAddressSpace w 2) hfr
      le_rfl) (fits_zero w) (mReg_ne (by decide)) (out' := out1) (by
      simp [zeroAddressSpace, WordRAM.AddressSpace.write?, hyb.regs_fits mOutTag, out1])
  have s1 := storeOutputPeak (w := w) (regs := Function.update y.regs mCur 0) (src := mOutVal)
    (idx := 1) (threeAddressSpaceStore_frontier_le (y.addressSpaces ()) inp out1 hfr le_rfl)
    (by fits) (mReg_ne (by decide)) (out' := outBankOf w y) (by
      simp [WordRAM.AddressSpace.write?, hyb.regs_fits mOutVal, out1, outBankOf])
  have hyemb : y.embedPort (fun () => .state) (callStore stBank inp w 2) =
      ⟨y.regs, callStore (y.addressSpaces ()) inp w 2⟩ :=
    AddressSpace.Data.ext rfl ((congrArg (Function.extend _ · _)
      (funext fun () => rfl)).trans (embedStore_callStore (y.addressSpaces ()) stBank inp w 2))
  rw [hyemb]
  exact .of_codeExecPeak ((peakSeq s0 s1).mono (fun _ _ ⟨hz, hp⟩ =>
    ⟨hz.trans (AddressSpace.Data.ext (Function.update_idem ..) rfl), hp⟩) le_rfl)

private theorem wrap_opCode_codeExecStore {U w L_peak : ℕ} {o : Dynamic.Op U}
    {stBank : WordRAM.AddressSpace} {μ : PMF (SData rResize)} {T_out : ℝ≥0∞}
    (hfr : stBank.frontier ≤ L_peak) (hw2 : Fits w 2)
    (hfits : ∀ x ∈ addressSpaceEncodeWords o, Fits w x)
    (hex : CodeExecDist w resizableOpCode
      ⟨loadedRegs (addressSpaceEncodeWords o), fun () => stBank⟩
      (fun _ => L_peak) T_out μ)
    (hbdd : ∀ y ∈ μ.support, SingleBounded w y) :
    let inp := addressSpaceEncode w o
    CodeExecStore w resizableAddressSpaceOpCode (callStore stBank inp w 2)
      (threeAddressSpacePeak L_peak inp.frontier 2) (T_out + 9)
      (μ.map (outStoreOf w inp)) := by
  intro inp
  let baseStore := callStore stBank inp w 2
  let outData (z : AddressSpace.Data ThreeAddressSpacePort rResize) :=
    AddressSpace.Data.mk (Function.update z.regs mCur 1)
      (outStoreOf w inp ⟨z.regs, fun () => z.addressSpaces .state⟩)
  have hout (y : SData rResize) :
      outData (y.embedPort (fun () => .state) baseStore) =
        ⟨Function.update y.regs mCur 1, outStoreOf w inp y⟩ := by
    simp only [outData, AddressSpace.Data.embedPort,
      (Function.injective_of_subsingleton _).extend_apply _ baseStore ()]
  refine .of_codeExecDist (((resizableInputWrapper_exec (by cases o <;> rfl) hfr hw2 hfits).seq_pure
    ((embedPeak_state stBank inp w L_peak 2 ▸ hex.mapPort
      (σ₂ := ThreeAddressSpaceSig (.readWrite .full))
      (fun () => ThreeAddressSpacePort.state) (Function.injective_of_subsingleton _)
      (fun () => le_rfl) baseStore).seq
      (μ₂ := fun z => PMF.pure (outData z)) (T₂ := fun _ => (4 : ℕ)) fun z hz => by
        supp_cases hz with ⟨y, hy, rfl⟩
        rw [hout y]
        exact resizableOutputWrapper_exec hw2 (hbdd y hy)
          (hex.post_frontier_le y hy ()))).congr_dist rfl (le_of_eq (by
      rw [Cslib.Probability.PMF.tsum_mul_const]
      push_cast
      ring))) ?_
  rw [PMF.bind_map, PMF.map_bind]
  exact congrArg (μ.bind ·) (funext fun y => by
    simpa only [Function.comp_apply, PMF.pure_map] using
      congrArg (PMF.pure ∘ AddressSpace.Data.addressSpaces) (hout y))

/-- Exact resting word footprint after executing `prefOps` from `EpochState.empty U`. -/
@[expose]
def epochSpaceBound (U V w : ℕ) (prefOps : List (Dynamic.Op U)) : ℕ :=
  let st := EpochState.run V (EpochState.empty U) prefOps
  compactedEpochWords U V w st.cap (Dictionary.dom st.dict).card

/-- Exact stepwise peak word footprint on `o` after executing `prefOps` from `EpochState.empty U`.
-/
@[expose]
def epochPeakSpaceBound (U V w : ℕ) (prefOps : List (Dynamic.Op U)) (o : Dynamic.Op U) : ℕ :=
  let st := EpochState.run V (EpochState.empty U) prefOps
  stepExactPeakWords V w st.cap st.dict o

@[simp]
theorem epochSpaceBound_nil (U V w : ℕ) :
    epochSpaceBound U V w [] = 8 := by
  simp [epochSpaceBound, EpochState.run, EpochState.empty, compactedEpochWords, rootHdrWords]

/-- `ObliviousPeakFits` with `epochPeakSpaceBound` is equivalent to `ReachedEpochsFit` at base `0`.
-/
theorem obliviousPeakFits_iff_reachedEpochsFit {U V w : ℕ}
    (prefOps remOps : List (Dynamic.Op U)) :
    ObliviousPeakFits w (epochPeakSpaceBound U V w) prefOps remOps ↔
      ReachedEpochsFit V w 0 (EpochState.run V (EpochState.empty U) prefOps) remOps := by
  induction remOps generalizing prefOps with
  | nil => rfl
  | cons o os ih =>
    dsimp only [ObliviousPeakFits, ReachedEpochsFit, epochPeakSpaceBound]
    rw [Nat.zero_add, ih (prefOps ++ [o]), EpochState.run_append, EpochState.run_cons,
      EpochState.run_nil]

theorem epochAnchorInv_run {U V : ℕ} (hU_pos : 0 < U) {st : EpochState U}
    {ops : List (Dynamic.Op U)}
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hvh : (Dynamic.spec U V U).ValidHistory st.dict ops) :
    let st' := EpochState.run V st ops
    EpochAnchorInv U (Dictionary.dom st'.dict).card st'.cap st'.initCount := by
  induction ops generalizing st with
  | nil => exact hanc
  | cons o os ih =>
    exact ih (epochAnchorInv_step hU_pos hanc hvh.1) hvh.2

/-- Distributional sequence invariant on `ν` after executing a prefix reaching `st : EpochState U`
with canonical output trace `out_pref` in the three-address-space model at base `0`. -/
@[expose]
def EpochSeqInv {U : ℕ} (V w : ℕ) (st : EpochState U)
    (out_pref : List (Sigma (Dynamic.Op.Result (U := U))))
    (ν : PMF (SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
      (AddressSpaceStore ThreeAddressSpacePort))) : Prop :=
  (∀ t ∈ ν.support,
    EpochRep U V w 0 st t.latent (AddressSpace.Data.init (r := rResize) (fun () => t.data .state)) ∧
    t.transcript = out_pref) ∧
  (0 < (Dictionary.dom st.dict).card →
    ν.map (fun t => t.latent.seedAt st.cap) = PMF.uniformOfFintype (QuotHashSeed U st.cap))

private theorem loadedRegs_props {U w : ℕ} {o : Dynamic.Op U} (hw2 : Fits w 2)
    (hfits : ∀ x ∈ addressSpaceEncodeWords o, Fits w x) :
    (∀ i, Fits w (loadedRegs (addressSpaceEncodeWords o) i)) ∧
      loadedRegs (addressSpaceEncodeWords o) mBase = 0 ∧
      resizableArgMatch o (loadedRegs (addressSpaceEncodeWords o)) := by
  have hget := ((WordRAM.AddressSpace.bounded_ofList_iff (width := w)).mpr hfits).mem_fits
  refine ⟨fun i => ?_, by simp [loadedRegs, mBase, mTag, mArgU, mArgV, mCur],
    by cases o <;> simp [resizableArgMatch, addressSpaceEncodeWords, loadedRegs, mTag, mArgU,
      mArgV, mCur]⟩
  have upd {f : Fin rResize → ℕ} {v : ℕ} {j : Fin rResize}
      (hf : Fits w (f i)) (hv : Fits w v) : Fits w (Function.update f j v i) := by
    rcases eq_or_ne i j with rfl | hne <;> update_simp <;> assumption
  exact upd (upd (upd (upd (upd (fits_zero w) (hget 0)) (by fits)) (hget 1)) hw2) (hget 2)

private theorem epochRep_bounds {U V w : ℕ} {st : EpochState U} {ls : LatentSeed U}
    {stBank : WordRAM.AddressSpace}
    (hrep : EpochRep U V w 0 st ls (AddressSpace.Data.init (r := rResize) (fun () => stBank))) :
    Fits w 2 ∧ 0 < U ∧ Fits w U ∧ V ≤ 2 ^ w := by
  have hbt := hrep.compacted_rep.bounded
  obtain ⟨_, hU, hV⟩ := rootHeaderValid_bounds hbt hrep.compacted_rep.root_hdr
  have h8 : 8 ≤ stBank.frontier := by
    have hfr := hrep.compacted_rep.frontier_eq
    have he := eight_le_compactedEpochWords U V w st.cap (Dictionary.dom st.dict).card
    dsimp only [SData.frontier, AddressSpace.Data.init] at hfr
    omega
  have hfr_fit : Fits w stBank.frontier := hbt.frontier_fits
  exact ⟨by fits, hrep.compacted_rep.pos_U, hU, hV⟩

/-- Lifts `resizableOpCode_step_pointwise` at base `0` across the 5-instruction input loader and
4-instruction output store onto `ThreeAddressSpacePort`. -/
private theorem resizableAddressSpaceOpCode_step_pointwise {U V w : ℕ}
    {st : EpochState U} {ls : LatentSeed U} {stBank : WordRAM.AddressSpace}
    (o : Dynamic.Op U)
    (hrep_t : EpochRep U V w 0 st ls (AddressSpace.Data.init (r := rResize) (fun () => stBank)))
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hval : (Dynamic.spec U V U).valid st.dict o)
    (hfit_peak : Fits w (stepExactPeakWords V w st.cap st.dict o)) :
    let n := (Dictionary.dom st.dict).card
    let st' := st.step V o
    let n' := (Dictionary.dom st'.dict).card
    let inp := addressSpaceEncode w o
    ∃ (μ_step : PMF (StepOutcome (LatentSeed U) o.Result
        (AddressSpaceStore ThreeAddressSpacePort))) (T_step : ℝ≥0∞),
      CodeExecStore w resizableAddressSpaceOpCode (callStore stBank inp w 2)
        (threeAddressSpacePeak (stepExactPeakWords V w st.cap st.dict o) inp.frontier 2)
        T_step (μ_step.map StepOutcome.data) ∧
      (∀ q ∈ μ_step.support,
        EpochRep U V w 0 st' q.latent (.init (fun () => q.data .state)) ∧
        q.result = ((Dynamic.spec U V U).stepFn st.dict o).2 ∧
        addressSpaceDecode o (q.data .output) = some q.result) ∧
      (0 < n' →
        if st'.cap = st.cap then
          0 < n ∧ μ_step.map (fun q => q.latent.seedAt st.cap) = PMF.pure (ls.seedAt st.cap)
        else
          μ_step.map (fun q => q.latent.seedAt st'.cap) =
            PMF.uniformOfFintype (QuotHashSeed U st'.cap)) ∧
      T_step + (∑' q, μ_step q *
          (resizablePotential U w st'.cap n' st'.initCount 0
            (AddressSpace.Data.init (r := rResize) (fun () => q.data .state)) : ℝ≥0∞)) ≤
        (resizablePotential U w st.cap n st.initCount 0
          (AddressSpace.Data.init (r := rResize) (fun () => stBank)) : ℝ≥0∞) +
          ((resizableBaseCharge + 9 : ℕ) : ℝ≥0∞) +
          (12 * inEpochFactor : ℝ≥0∞) *
            (if 0 < n then
              (probeExcess st.cap (qStage1 U st.cap (ls.seedAt st.cap).top)
                (polyStage2 U st.cap) (ls.seedAt st.cap).bot (Dictionary.dom st.dict)
                (opKey o) : ℝ≥0∞)
            else 0) := by
  intro n st' n' inp
  obtain ⟨hw2, _, hU, hV⟩ := epochRep_bounds hrep_t
  have hfits_w := addressSpaceEncodeWords_fits hw2 hU hV hval
  obtain ⟨hregs_fit, hregs_base, hregs_arg⟩ := loadedRegs_props hw2 hfits_w
  obtain ⟨μ_raw, T_raw, hex, hout_all, hseed, hcost⟩ := resizableOpCode_step_pointwise (base := 0)
    o hanc (hrep_t.withRegs hregs_fit hregs_base)
    hval hregs_arg (by simpa only [Nat.zero_add] using hfit_peak)
  let toStore (q : StepOutcome (LatentSeed U) o.Result (SData rResize)) :
      StepOutcome (LatentSeed U) o.Result (AddressSpaceStore ThreeAddressSpacePort) :=
    ⟨q.latent, outStoreOf w inp q.data, q.result⟩
  have hex_st := wrap_opCode_codeExecStore
    (by simpa only [Nat.zero_add, AddressSpace.Data.init] using hex.frontier_le ()) hw2 hfits_w
    (by simpa only [Nat.zero_add, AddressSpace.Data.init] using hex) fun y hy =>
      let ⟨q, hq, hq'⟩ := (PMF.mem_support_map_iff ..).mp hy
      hq' ▸ (hout_all q hq).1.compacted_rep.bounded
  refine ⟨μ_raw.map toStore, T_raw + 9,
    by simpa only [PMF.map_comp, Function.comp_def, toStore] using hex_st,
    fun q hq => ?_, fun hn'_pos => ?_, ?_⟩
  · obtain ⟨qr, hqr, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
    obtain ⟨hrep_q, hres_q, hdec_q, _⟩ := hout_all qr hqr
    exact ⟨hrep_q.withRegs (fun _ => fits_zero w) rfl, hres_q,
      (addressSpaceDecode_outBankOf w o qr.data).trans hdec_q⟩
  · simpa only [PMF.map_comp, Function.comp_def, toStore] using hseed hn'_pos
  · rw [Cslib.Probability.PMF.tsum_map_mul, add_right_comm]
    refine (add_le_add hcost le_rfl).trans_eq ?_
    rw [mul_ite, mul_zero, Nat.cast_add, Nat.cast_ofNat, add_assoc, add_right_comm _ _ 9,
      ← add_assoc]
    rfl

/-- **Single-Step Expected Amortized Bound
(`resizableAddressSpaceOpCode_step_expected_amortized`):**
From any sequence distribution `ν` satisfying `EpochSeqInv V w st out_pref ν`, executing one
admissible operation `o` via `resizableAddressSpaceOpCode` preserves `EpochSeqInv` at
`st' = st.step V o` and pays expected instruction cost plus expected potential change at most
`resizableCharge + 9`. -/
theorem resizableAddressSpaceOpCode_step_expected_amortized {U V w : ℕ}
    {st : EpochState U} {out_pref : List (Sigma (Dynamic.Op.Result (U := U)))}
    {ν : PMF (SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
      (AddressSpaceStore ThreeAddressSpacePort))}
    (o : Dynamic.Op U)
    (hanc : EpochAnchorInv U (Dictionary.dom st.dict).card st.cap st.initCount)
    (hval : (Dynamic.spec U V U).valid st.dict o)
    (hfit_peak : Fits w (stepExactPeakWords V w st.cap st.dict o))
    (hinv : EpochSeqInv V w st out_pref ν) :
    let n := (Dictionary.dom st.dict).card
    let st' := st.step V o
    let n' := (Dictionary.dom st'.dict).card
    let a := ((Dynamic.spec U V U).stepFn st.dict o).2
    let inp := addressSpaceEncode w o
    ∃ (μ_step : SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
          (AddressSpaceStore ThreeAddressSpacePort) →
        PMF (StepOutcome (LatentSeed U) o.Result (AddressSpaceStore ThreeAddressSpacePort)))
      (T_step : SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
          (AddressSpaceStore ThreeAddressSpacePort) → ℝ≥0∞),
      (∀ t ∈ ν.support,
        (t.data .state).Bounded ∧
        (t.data .state).width = w ∧
        inp.Bounded ∧
        CodeExecStore w resizableAddressSpaceOpCode (callStore (t.data .state) inp w 2)
          (threeAddressSpacePeak (stepExactPeakWords V w st.cap st.dict o) inp.frontier 2)
          (T_step t) ((μ_step t).map StepOutcome.data) ∧
        ∀ q ∈ (μ_step t).support,
          (q.data .state).Bounded ∧
          (q.data .state).width = w ∧
          (q.data .state).frontier = compactedEpochWords U V w st'.cap n' ∧
          addressSpaceDecode o (q.data .output) = some q.result) ∧
      EpochSeqInv V w st' (out_pref ++ [⟨o, a⟩])
        (ν.bind fun t => (μ_step t).map (t.appendStep o)) ∧
      (∑' t, ν t * T_step t) +
          (∑' q_seq, (ν.bind fun t => (μ_step t).map (t.appendStep o)) q_seq *
            (resizablePotential U w st'.cap n' st'.initCount 0
              (AddressSpace.Data.init (r := rResize) (fun () => q_seq.data .state)) : ℝ≥0∞)) ≤
        (∑' t, ν t * (resizablePotential U w st.cap n st.initCount 0
            (AddressSpace.Data.init (r := rResize) (fun () => t.data .state)) : ℝ≥0∞)) +
          ((resizableCharge + 9 : ℕ) : ℝ≥0∞) := by
  classical
  intro n st' n' a inp
  obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
  obtain ⟨hw2, _, hU, hV⟩ := epochRep_bounds (hinv.1 t₀ ht₀).1
  have hinp_bdd : inp.Bounded :=
    WordRAM.AddressSpace.bounded_ofList_iff.mpr (addressSpaceEncodeWords_fits hw2 hU hV hval)
  have : Nonempty (PMF (StepOutcome (LatentSeed U) o.Result
      (AddressSpaceStore ThreeAddressSpacePort))) :=
    ⟨PMF.pure ⟨LatentSeed.empty U, fun _ => WordRAM.AddressSpace.empty w, a⟩⟩
  choose! μ_step T_step hspec using fun t (ht : t ∈ ν.support) =>
    resizableAddressSpaceOpCode_step_pointwise o (hinv.1 t ht).1 hanc hval hfit_peak
  refine ⟨μ_step, T_step, fun t ht => ?_, ⟨fun q_seq hq_seq => ?_, fun hn'_pos => ?_⟩, ?_⟩
  · obtain ⟨⟨hrep_t, _⟩, ⟨hex_st, hout_all, _, _⟩⟩ := And.intro (hinv.1 t ht) (hspec t ht)
    refine ⟨hrep_t.compacted_rep.bounded.bdd.2 (), hrep_t.compacted_rep.bounded.width_eq,
      hinp_bdd, hex_st, fun q hq => let ⟨hrep_q, _, hdec_q⟩ := hout_all q hq
        ⟨hrep_q.compacted_rep.bounded.bdd.2 (), hrep_q.compacted_rep.bounded.width_eq,
          by simpa only [Nat.zero_add, SData.frontier, AddressSpace.Data.init] using
            hrep_q.compacted_rep.frontier_eq,
          hdec_q⟩⟩
  · supp_cases hq_seq with ⟨t, ht, q, hq, rfl⟩
    obtain ⟨hrep_q, hres_q, _⟩ := (hspec t ht).2.1 q hq
    exact ⟨hrep_q, by simp only [SeqOutcome.appendStep, (hinv.1 t ht).2, hres_q, a]⟩
  · rw [PMF.map_bind]
    simp_rw [PMF.map_comp]
    have hseed t (ht : t ∈ ν.support) := (hspec t ht).2.2.1 hn'_pos
    by_cases hcap : st'.cap = st.cap
    · refine (show ∀ C, C = st.cap → (ν.bind fun t => (μ_step t).map (·.latent.seedAt C)) =
          PMF.uniformOfFintype (QuotHashSeed U C) from by
        rintro _ rfl
        rw [Cslib.Probability.PMF.bind_congr_on_support ν _
          (fun t => PMF.pure (t.latent.seedAt st.cap)) fun t ht =>
            (ite_eq_left hcap ▸ hseed t ht).2]
        exact hinv.2 (ite_eq_left hcap ▸ hseed t₀ ht₀).1) st'.cap hcap
    · rw [Cslib.Probability.PMF.bind_congr_on_support ν _
        (fun _ => PMF.uniformOfFintype (QuotHashSeed U st'.cap)) fun t ht => by
          have hst := hseed t ht
          rwa [ite_eq_right hcap] at hst,
        PMF.bind_const]
  · rw [Cslib.Probability.PMF.tsum_bind_mul, ← tsum_add]
    simp_rw [Cslib.Probability.PMF.tsum_map_mul, ← mul_add]
    let prFn (θ₀ : QuotHashSeed U st.cap) : ℝ≥0∞ :=
      (probeExcess st.cap (qStage1 U st.cap θ₀.top) (polyStage2 U st.cap) θ₀.bot
        (Dictionary.dom st.dict) (opKey o) : ℝ≥0∞)
    refine (tsum_mul_le_of_le ν (B := resizableBaseCharge + 9) (c := 12 * inEpochFactor) (P := 5)
      (g := fun t => (resizablePotential U w st.cap n st.initCount 0
        (AddressSpace.Data.init (r := rResize) (fun () => t.data .state)) : ℝ≥0∞))
      (p := fun t => if 0 < n then prFn (t.latent.seedAt st.cap) else 0)
      (fun t ht => (hspec t ht).2.2.2.trans_eq (by rw [Nat.cast_add, Nat.cast_ofNat, add_assoc]))
      ?_).trans_eq (by
        unfold resizableCharge
        push_cast
        ring)
    by_cases hn_pos : 0 < n
    · obtain ⟨hn_le_cap, _, hcap_U⟩ := epochValid_iff_capacity_bounds.mp hanc.1
      simpa only [hn_pos, ↓reduceIte,
        ← Cslib.Probability.PMF.tsum_map_mul ν (fun t => t.latent.seedAt st.cap) prFn,
        hinv.2 hn_pos] using tsum_uniform_probeExcess_reducedPolyHash_le_five hcap_U
          (Dictionary.dom st.dict) (opKey o) (Finset.card_erase_le.trans hn_le_cap)
    · simp [hn_pos]

/-- **Multi-Step Trajectory-Relative Expected Amortized Execution
(`resizableAddressSpaceOpCode_steps_expected_amortized`):**
Across any admissible operation sequence `remOps` from prefix `prefOps` whose trajectory peaks fit
in `w`-bit words (`ReachedEpochsFit V w 0 st remOps`), `P` (with `P.opCode =
resizableAddressSpaceOpCode`) executes under `AddressSpace.Randomized.ExecSteps`, produces the exact
canonical dictionary transcript, preserves `EpochSeqInv`, and uses at most
`E[Φ_init] + remOps.length * (resizableCharge + 9)` expected instructions. -/
theorem resizableAddressSpaceOpCode_steps_expected_amortized {U V w : ℕ}
    (P : DSCode .full .exact rResize) (hP_op : P.opCode = resizableAddressSpaceOpCode)
    (prefOps remOps : List (Dynamic.Op U))
    {out_pref : List (Sigma (Dynamic.Op.Result (U := U)))}
    (ν : PMF (SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
      (AddressSpaceStore ThreeAddressSpacePort)))
    (hvh : (Dynamic.spec U V U).ValidHistory
      (EpochState.run V (EpochState.empty U) prefOps).dict remOps)
    (hfit : ReachedEpochsFit V w 0 (EpochState.run V (EpochState.empty U) prefOps) remOps)
    (hanc : EpochAnchorInv U
      (Dictionary.dom (EpochState.run V (EpochState.empty U) prefOps).dict).card
      (EpochState.run V (EpochState.empty U) prefOps).cap
      (EpochState.run V (EpochState.empty U) prefOps).initCount)
    (hinv : EpochSeqInv V w (EpochState.run V (EpochState.empty U) prefOps) out_pref ν) :
    let st := EpochState.run V (EpochState.empty U) prefOps
    let st_fin := EpochState.run V st remOps
    ∃ (ν_final : PMF (SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
        (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops : ℝ≥0∞),
      ExecSteps P ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U))
        (LatentSeed U) w w w (epochSpaceBound U V w) (epochPeakSpaceBound U V w)
        (addressSpaceEncode w) (fun _ => 2) addressSpaceDecode prefOps remOps ν ν_final T_ops ∧
      EpochSeqInv V w st_fin (out_pref ++ ((Dynamic.spec U V U).run st.dict remOps).2) ν_final ∧
      T_ops + (∑' q_seq, ν_final q_seq *
          (resizablePotential U w st_fin.cap (Dictionary.dom st_fin.dict).card st_fin.initCount
            0 (AddressSpace.Data.init (r := rResize) (fun () => q_seq.data .state)) : ℝ≥0∞)) ≤
        (∑' t, ν t * (resizablePotential U w st.cap (Dictionary.dom st.dict).card st.initCount
            0 (AddressSpace.Data.init (r := rResize) (fun () => t.data .state)) : ℝ≥0∞)) +
          ((remOps.length * (resizableCharge + 9) : ℕ) : ℝ≥0∞) := by
  induction remOps generalizing prefOps out_pref ν with
  | nil =>
    exact ⟨ν, 0, .nil prefOps ν,
      by simpa only [EpochState.run_nil, StateTransitionSpec.run_nil, List.append_nil] using hinv,
      by simp⟩
  | cons o os ih =>
    set st := EpochState.run V (EpochState.empty U) prefOps
    obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
    obtain ⟨_, hU_pos, _, _⟩ := epochRep_bounds (hinv.1 t₀ ht₀).1
    obtain ⟨μ_step, T_step, hstep_exec, hinv_next, hcost_step⟩ :=
      resizableAddressSpaceOpCode_step_expected_amortized o hanc hvh.1
        (by simpa only [Nat.zero_add] using hfit.1) hinv
    have hrun_next : EpochState.run V (EpochState.empty U) (prefOps ++ [o]) = st.step V o := by
      rw [EpochState.run_append, EpochState.run_cons, EpochState.run_nil]
    obtain ⟨ν_final, T_rest, hex_rest, hinv_fin, hcost_rest⟩ :=
      ih (prefOps ++ [o]) (ν.bind fun t => (μ_step t).map (t.appendStep o))
        (hrun_next.symm ▸ hvh.2) (hrun_next.symm ▸ hfit.2)
        (by rw [hrun_next]; exact epochAnchorInv_step hU_pos hanc hvh.1)
        (hrun_next.symm ▸ hinv_next)
    refine ⟨ν_final, (∑' t, ν t * T_step t) + T_rest, .cons (fun t ht => ?_) hex_rest,
      by rwa [hrun_next, List.append_assoc, List.singleton_append] at hinv_fin, ?_⟩
    · obtain ⟨hbdd_t, hw_t, hinp_t, hex_t, hq_all⟩ := hstep_exec t ht
      exact ⟨hbdd_t, hw_t, hinp_t, hP_op.symm ▸ hex_t, fun q hq => by
        obtain ⟨hbdd_q, hw_q, hfr_q, hdec_q⟩ := hq_all q hq
        exact ⟨hbdd_q, hw_q, by
          unfold epochSpaceBound
          rw [hrun_next]
          exact hfr_q.le, hdec_q⟩⟩
    · rw [hrun_next] at hcost_rest
      set E_fin := ∑' q_seq, ν_final q_seq *
        (resizablePotential U w (EpochState.run V (st.step V o) os).cap
          (Dictionary.dom (EpochState.run V (st.step V o) os).dict).card
          (EpochState.run V (st.step V o) os).initCount 0
          (AddressSpace.Data.init (r := rResize) (fun () => q_seq.data .state)) : ℝ≥0∞)
      calc ((∑' t, ν t * T_step t) + T_rest) + E_fin
          = (∑' t, ν t * T_step t) + (T_rest + E_fin) := by ac_rfl
        _ ≤ ((∑' t, ν t * T_step t) + _) + ((os.length * (resizableCharge + 9) : ℕ) : ℝ≥0∞) := by
            rw [add_assoc]
            exact add_le_add le_rfl hcost_rest
        _ ≤ _ := by
            rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.cast_add]
            exact (add_le_add hcost_step le_rfl).trans_eq (by ac_rfl)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

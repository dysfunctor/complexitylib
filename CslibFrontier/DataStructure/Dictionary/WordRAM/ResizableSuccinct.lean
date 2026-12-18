/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Resizable Succinct Dynamic Dictionary on the Address-Space Word RAM

This module packages the resizable succinct dynamic dictionary supporting `insert`, `delete`, and
`query` over `Cslib.WordRAM.Basis.exact` and `Cslib.WordRAM.Basis.standard` on the unified
three-address-space word RAM (`Cslib.WordRAM.AddressSpace`), certified as reusable
`Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequenceImpl` certificates
(`obliviousImpl` and `obliviousImplStandard`) for
`(Cslib.DataStructure.Dictionary.Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U)`.

## Mathematical and algorithmic design

This synthesis combines expected amortized `O(1)` oblivious instructions, explicit stored 3-wise
independent quotient hashing, and strict `1 · OPT(U, V, n)` persistent-state resting and
migration-peak space, and is **original to this formalization** (deamortized high-probability
bounds remain open under `#3167`). It draws on the bucket partition and fingerprint-indexed buckets
of [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA 2024,
Sections 3-4 and 6][BenderFarachColtonKuszmaulKuszmaul2024], one-round Feistel quotienting
([Arbitman, Naor, and Segev, FOCS 2010, Claim 5.7][ArbitmanNaorSegev2010];
[Bender, Conway, Farach-Colton, Kuszmaul, and Tagliavini, *J. ACM* 2023,
Section 7][BenderConwayFarachColtonKuszmaulTagliavini2023]), fixed-width full slabs with a shared
tail pool ([Bender, Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu, STOC 2022, Sections 5.2
and 6.1, Lemma 24][BenderFarachColtonKuszmaulKuszmaulLiu2022]), and word-granular frontier resizing
(`.grow` and `.shrink`)
([Kuszmaul, Liang, and Zhou, SODA 2026, Section 5.1][KuszmaulLiangZhou2026]):

1. **Metadata-first compacted epoch layout and `U - 1` / `V - 1` root header (`Params`,
   `InEpoch`)**:
   * When empty (`n_t = 0`), the dictionary occupies only the 8-word persistent root header
     `[U - 1, V - 1, w, keyBits U, valBits V, 0, 0, 0]` at `[0, 8)` in the `.state` address space
     (`initCode` embeds directly via `Code.mapPort` in `initSteps = 59` deterministic instructions
     with zero wrapper overhead). Storing `U - 1` and `V - 1` supports full-word value ranges
     `V = 2 ^ w` without overflowing `w`-bit words.
   * When active (`1 ≤ n_t ≤ N ≤ min (4 * n_t) U`), metadata sits at `[0, offCompItems U w N)`
     below a dense `[0, n_t)` stream of `(quotient, value)` pairs packed into
     `compactedItemWords U V w N n_t` words, linked to physical slab/tail coordinates via
     `denseOfCirc`. Resting `.state` frontier never exceeds
     `Dynamic.succinctWords 1355 441 U V w n_t` words (`1 · OPT`: at most
     `Dynamic.optBits U V n_t + 1355 * n_t * Dynamic.logLogFactor n_t + 442 * w` bits).
2. **In-place `1 · OPT` capacity-doubling and capacity-halving rebuilds (`Migration`)**:
   * An `insert` at `n_t = N < U` or a `delete` at `2 ≤ n_t` with `4 * (n_t - 1) < N` triggers
     `migrateActiveCode`, shifting the packed item stream into a shared upper arena, initializing
     fresh metadata for `N' = targetCap U n_t = min (2 * n_t) U`, sampling a fresh uniform 3-wise
     independent quotient-hash seed (`QuotHashSeed U N'`) in place via `resampleHashCode`,
     streaming all `n_t` items left-to-right without holding two separate item arrays, and
     shrinking trailing arena slack via `shrinkCode`.
   * Across every intermediate step, both in-epoch and during capacity migrations, the `.state`
     frontier never exceeds `Dynamic.succinctWords 2699 888 U V w (max n_t n_{t+1})` words
     (`1 · OPT`, never `2 · OPT`), sharpening to `Dynamic.succinctWords 1355 441 U V w (max n_t
     n_{t+1})` words on non-migrating operations.
3. **Three-address-space ABI and expected amortized `O(1)` time**:
   * The read-only 3-word `.input` address space carries `[tag, key, value]`, the fixed 2-word
     `.output` address space receives `[outTag, outVal]`, and the resizable `.state` address space
     holds the persistent dictionary starting at offset `0`. Each call starts with zeroed CPU
     registers, runs a 5-instruction input preamble, dispatches `resizableOpCode` on
     `.state`, and finishes with a 4-instruction output epilogue (`resizableCharge + 9` expected
     amortized instructions per operation).
   * The operation sequence `ops : List (Dynamic.Op U)` is oblivious (fixed before initialization
     randomness). Single-cell `Op.grow` is zero-initialized, appending a `0` word at the current
     frontier.
4. **Program specialization**:
   * `(subroutineCode U V w).opCode = resizableAddressSpaceOpCode` does not depend on `(U, V, w)`.
     `initCode U V w` depends on `(U, V, w)` only through the five header constants written to
     `[0, 5)`, and neither program inspects the ambient word width (`¬(subroutineCode U V
     w).ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.initSteps`, `initCode`: 59-instruction
  empty-dictionary initializer allocating and populating the 8-word root header.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.subroutineCode`,
  `subroutineCodeStandard`: three-address-space `DSCode .full` bundles over `Basis.exact` and
  `Basis.standard`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.obliviousImpl`,
  `obliviousImplStandard`: `AddressSpace.Randomized.ObliviousSequenceImpl` certificates over
  `Basis.exact` and `Basis.standard`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.stepSuccinctPeakWords`: pure
  `Dynamic.succinctWords 2699 888 U V w (max #(dom s) #(dom s'))` `1 · OPT` peak-word function.

## Main results

* `not_readsWidth_initCode`, `not_readsWidth_subroutineCode`,
  `not_readsWidth_subroutineCodeStandard`: width-independence (`¬ReadsWidth`) of `initCode`,
  `subroutineCode`, and `subroutineCodeStandard`.
* `initCode_exec`: deterministic `SingleExec` specification for `initCode`.
* `epochSpaceBound_le_succinctWords`, `w_mul_epochSpaceBound_le_bits`: resting `1 · OPT` word and
  bit footprint bounds (`Dynamic.succinctWords 1355 441 U V w n_t`) along any valid prefix.
* `epochPeakSpaceBound_le_succinctWords`, `epochPeakSpaceBound_inEpoch_le_succinctWords`,
  `w_mul_epochPeakSpaceBound_le_bits`: stepwise `1 · OPT` peak word and bit bounds
  (`Dynamic.succinctWords 2699 888 U V w (max n_t n_{t+1})`, `1355, 441` in-epoch; never `2 · OPT`).
* `obliviousPeakFits_of_succinctWords`: discharges `ObliviousPeakFits` from pure
  `PeakFitsOpSeq` over `stepSuccinctPeakWords`.
* `seq_expected_amortized`, `seq_expected_amortized_standard`: end-to-end `O(|ops| + 1)` expected
  instruction time, resting and stepwise-peak `1 · OPT` `.state` space, and distributional
  correctness theorems over `Basis.exact` and `Basis.standard`.

## References

* [Y. Arbitman, M. Naor, and G. Segev, *Backyard Cuckoo Hashing: Constant Worst-Case Operations
  with a Succinct Representation*, Claim 5.7][ArbitmanNaorSegev2010]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*, Sections 5.2 and
  6.1][BenderFarachColtonKuszmaulKuszmaulLiu2022]
* [M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul, and G. Tagliavini,
  *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*,
  Section 7][BenderConwayFarachColtonKuszmaulTagliavini2023]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul,
  *Modern Hashing Made Simple*, Sections 3-4 and 6][BenderFarachColtonKuszmaulKuszmaul2024]
* [W. Kuszmaul, J. Liang, and R. Zhou, *Succinct Dynamic Rank/Select: Bypassing the Tree-Structure
  Bottleneck*, Section 5.1][KuszmaulLiangZhou2026]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM
open Cslib.WordRAM.AddressSpace (CodeExecDist ThreeAddressSpacePort growCode
  growCode_not_readsWidth growPost)
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized
open Cslib.DataStructure.SeedCoupled (LatentState SeqOutcome)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.Probability
open scoped ENNReal

/-! ## Section 1: Empty-Dictionary Initializer (`initCode`) and `DSCode` -/

/-- Exact instruction budget (`59` steps) for `initCode U V w`. -/
@[expose]
def initSteps : ℕ := 59

private noncomputable def initStoreConstCode (off val : ℕ) : SCode rResize :=
  .seq (.op (.const mRes val)) (storeAtOffCode mBase mRes mCur off)

private theorem not_readsWidth_initStoreConstCode (off val : ℕ) :
    ¬(initStoreConstCode off val).ReadsWidth := by
  simp [initStoreConstCode, AddressSpace.Op.ReadsWidth, not_readsWidth_storeAtOffCode]

private theorem initStoreConstCode_exec {w L_peak base off val : ℕ} {x : SData rResize}
    (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak) (hbase : x.regs mBase = base)
    (hoff_fit : Fits w off) (hval_fit : Fits w val) (hlt : base + off < x.frontier) :
    ∃ y : SData rResize,
      SingleExec w L_peak (initStoreConstCode off val) x 4 (· = y) ∧
      SingleBounded w y ∧
      y.frontier = x.frontier ∧
      y.regs mBase = base ∧
      y.mem (base + off) = val ∧
      (∀ a, a ≠ base + off → y.mem a = x.mem a) := by
  obtain ⟨hs1, hx1b⟩ := SingleExec.const_bdd mRes val hx hL hval_fit
  have hbase1 : (x.set mRes val).regs mBase = base := by simp [hbase]
  obtain ⟨hs2, hyb⟩ := storeAtOffCode_exec (rAddr := mBase) (rSrc := mRes) (rTmp := mCur)
    (off := off) (val := val) hx1b hL (mReg_ne (by decide)) (mReg_ne (by decide)) hbase1
    (by simp) hoff_fit hlt
  let y : SData _ := ((x.set mRes val).set mCur (base + off)).write () (base + off) val
  have hy_base : y.regs mBase = base := by simp [y, hbase]
  exact ⟨y, (hs1.seq_eq hs2).mono (by decide) (fun _ h => h), hyb, rfl, hy_base,
    by simp [y], fun a ha => by simp [y, ha]⟩

/-- Initializer (`SCode rResize`) growing and zeroing the 8-word root header at
`[base, base + 8)` (`base = x₀.frontier`), recording `base` in `mBase`, and writing
`[U - 1, V - 1, w, keyBits U, valBits V, 0, 0, 0]`. -/
noncomputable def initCode (U V w : ℕ) : SCode rResize :=
  .seq (.op (.const mK 8)) <|
  .seq (growCode () sCanGrow mK mRes mCur mIdx mOne) <|
  .seq (.op (.copy mBase mRes)) <|
  .seq (initStoreConstCode 0 (U - 1)) <|
  .seq (initStoreConstCode 1 (V - 1)) <|
  .seq (initStoreConstCode 2 w) <|
  .seq (initStoreConstCode 3 (keyBits U))
       (initStoreConstCode 4 (valBits V))

/-- `initCode U V w` does not inspect the ambient word width via `Op.width`. -/
theorem not_readsWidth_initCode (U V w : ℕ) : ¬(initCode U V w).ReadsWidth := by
  simp [initCode, AddressSpace.Op.ReadsWidth, growCode_not_readsWidth,
    not_readsWidth_initStoreConstCode]

/-- Deterministic `SingleExec` specification for `initCode U V w`: from any `w`-bounded state
`x₀` at `x₀.frontier = base` with `Fits w (base + 8)`, `initCode U V w` runs in `initSteps = 59`
instructions within peak frontier `base + 8`, establishes `EpochRep` for `EpochState.empty U` and
`LatentSeed.empty U`, and preserves caller memory `[0, base)`. -/
theorem initCode_exec {U V w base : ℕ} {x₀ : SData rResize}
    (hx₀ : SingleBounded w x₀) (hfr₀ : x₀.frontier = base)
    (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V) (hV : V ≤ 2 ^ w)
    (hfit₈ : Fits w (base + 8)) :
    ∃ y : SData rResize,
      SingleExec w (base + 8) (initCode U V w) x₀ initSteps (· = y) ∧
      EpochRep U V w base (EpochState.empty U) (LatentSeed.empty U) y ∧
      (∀ addr < base, y.mem addr = x₀.mem addr) := by
  have hL₀ : x₀.frontier ≤ base + 8 := hfr₀ ▸ Nat.le_add_right base 8
  -- Step 1: `mK := 8` (1 step)
  let x₁ : SData _ := x₀.set mK 8
  obtain ⟨hs_k8, hx₁b⟩ := SingleExec.const_bdd mK 8 hx₀ hL₀ (by fits)
  have hx₁_fr : x₁.frontier = base := hfr₀
  have hx₁_k : x₁.regs mK = 8 := by simp [x₁]
  -- Step 2: `growCode () sCanGrow mK mRes mCur mIdx mOne` (37 steps)
  let x₂ : SData _ := growPost () mK mRes mCur mIdx mOne x₁
  have hs_gz : SingleExec w (base + 8)
      (growCode () sCanGrow mK mRes mCur mIdx mOne) x₁ 37 (· = x₂) :=
    (SingleExec.grow hx₁b mGrow_nodup (by fits) (by rw [hx₁_fr, hx₁_k])
      (by rwa [hx₁_fr, hx₁_k])).mono (by rw [hx₁_k]) fun _ h => h
  have hx₂_fr : x₂.frontier = base + 8 := by simp [x₂, hx₁_fr, hx₁_k]
  have hx₂_res : x₂.regs mRes = base := by
    simpa [x₂, growPost, SData.frontier] using hx₁_fr
  have hx₂b : SingleBounded w x₂ :=
    hx₁b.growPost (by fits) (by rwa [hx₁_fr, hx₁_k])
  -- Step 3: `mBase := mRes` (1 step)
  let x₃ : SData _ := x₂.set mBase base
  obtain ⟨hs_cp, hx₃b⟩ := SingleExec.copy_bdd mBase mRes base hx₂b hx₂_fr.le hx₂_res
  have hx₃_base : x₃.regs mBase = base := by simp [x₃]
  have hx₃_mem : x₃.mem = x₀.mem := rfl
  -- Steps 4..8: store `U - 1`, `V - 1`, `w`, `keyBits U`, `valBits V` into `base + 0 .. 4`
  have storeStep (off val : ℕ) {x : SData rResize} (hxb : SingleBounded w x)
      (hfr : x.frontier = base + 8) (hbase : x.regs mBase = base)
      (hoff : off < 8) (hval : Fits w val) :
      ∃ y : SData rResize, SingleExec w (base + 8) (initStoreConstCode off val) x 4 (· = y) ∧
        SingleBounded w y ∧ y.frontier = base + 8 ∧ y.regs mBase = base ∧ y.mem (base + off) = val ∧
        ∀ a, a ≠ base + off → y.mem a = x.mem a := by
    simpa only [hfr] using initStoreConstCode_exec hxb hfr.le hbase (by fits) hval (by omega)
  obtain ⟨x₄, hs_0, hx₄b, hx₄_fr, hx₄_base, hm₄_0, hm₄_ne⟩ :=
    storeStep 0 (U - 1) hx₃b hx₂_fr hx₃_base (by decide) (by fits)
  obtain ⟨x₅, hs_1, hx₅b, hx₅_fr, hx₅_base, hm₅_1, hm₅_ne⟩ :=
    storeStep 1 (V - 1) hx₄b hx₄_fr hx₄_base (by decide) (by fits)
  obtain ⟨x₆, hs_2, hx₆b, hx₆_fr, hx₆_base, hm₆_2, hm₆_ne⟩ :=
    storeStep 2 w hx₅b hx₅_fr hx₅_base (by decide) (by fits)
  obtain ⟨x₇, hs_3, hx₇b, hx₇_fr, hx₇_base, hm₇_3, hm₇_ne⟩ :=
    storeStep 3 (keyBits U) hx₆b hx₆_fr hx₆_base (by decide)
      (by unfold keyBits; fits [Nat.clog_le_of_le_pow hU.le])
  obtain ⟨y_fin, hs_4, hyb, hy_fin_fr, hy_base, hmy_4, hmy_ne⟩ :=
    storeStep 4 (valBits V) hx₇b hx₇_fr hx₇_base (by decide)
      (by unfold valBits; fits [Nat.clog_le_of_le_pow hV])
  have hex_all : SingleExec w (base + 8) (initCode U V w) x₀ initSteps (· = y_fin) :=
    (hs_k8.seq_eq <| hs_gz.seq_eq <| hs_cp.seq_eq <|
      hs_0.seq_eq <| hs_1.seq_eq <| hs_2.seq_eq <| hs_3.seq_eq hs_4).mono
      (by decide) (fun _ h => h)
  have hzero_ge5 : ∀ off, 5 ≤ off → y_fin.mem (base + off) = 0 := fun off hoff => by
    have hne (k : ℕ) (hk : k < 5) : base + off ≠ base + k :=
      (Nat.add_lt_add_left (hk.trans_le hoff) base).ne'
    rw [hmy_ne _ (hne 4 (by decide)), hm₇_ne _ (hne 3 (by decide)), hm₆_ne _ (hne 2 (by decide)),
      hm₅_ne _ (hne 1 (by decide)), hm₄_ne _ (hne 0 (by decide)), hx₃_mem]
    exact hx₀.zero_above (by rw [hfr₀]; exact Nat.le_add_right base off)
  have hbelow : ∀ addr < base, y_fin.mem addr = x₀.mem addr := fun addr hlt => by
    have hne (k : ℕ) : addr ≠ base + k := (hlt.trans_le (Nat.le_add_right base k)).ne
    rw [hmy_ne _ (hne 4), hm₇_ne _ (hne 3), hm₆_ne _ (hne 2), hm₅_ne _ (hne 1), hm₄_ne _ (hne 0),
      hx₃_mem]
  have hne_add (a b : ℕ) (hab : decide (a ≠ b) = true := by decide) : base + a ≠ base + b :=
    fun h => of_decide_eq_true hab (Nat.add_left_cancel h)
  have hhdr : RootHeaderValid U V w 0 0 0 base y_fin.mem := by
    refine ⟨hU, hU_pos, hV_pos, ?_, ?_,
      by rw [hmy_ne _ (hne_add 2 4), hm₇_ne _ (hne_add 2 3), hm₆_2],
      by rw [hmy_ne _ (hne_add 3 4), hm₇_3], hmy_4,
      hzero_ge5 5 (by decide), hzero_ge5 6 (by decide), hzero_ge5 7 (by decide)⟩
    · rw [← Nat.add_zero base, hmy_ne _ (hne_add 0 4), hm₇_ne _ (hne_add 0 3),
        hm₆_ne _ (hne_add 0 2), hm₅_ne _ (hne_add 0 1), hm₄_0]
    · rw [hmy_ne _ (hne_add 1 4), hm₇_ne _ (hne_add 1 3), hm₆_ne _ (hne_add 1 2), hm₅_1]
  exact ⟨y_fin, hex_all,
    ⟨LatentSeed.empty_cap U, by
      simpa only [EpochState.empty, Dictionary.dom_empty, Finset.card_empty] using
        compactedRep_empty hyb hy_fin_fr hhdr,
      hy_base, fun hpos => by simp [EpochState.empty] at hpos⟩, hbelow⟩

/-- Three-address-space `DSCode .full .exact rResize` bundle for the resizable succinct dynamic
dictionary (`initCode` embedded directly onto `.state` with zero wrapper overhead; `opCode =
resizableAddressSpaceOpCode`). -/
@[expose]
noncomputable def subroutineCode (U V w : ℕ) : DSCode .full .exact rResize where
  initCode := (initCode U V w).mapPort (fun () => .state) (fun () => le_rfl)
  opCode := resizableAddressSpaceOpCode

/-- Standard-basis (`Basis.standard`) three-address-space `DSCode` obtained via basis simulation. -/
noncomputable abbrev subroutineCodeStandard (U V w : ℕ) : DSCode .full .standard rResize :=
  (subroutineCode U V w).toStandard

/-- `subroutineCode U V w` does not inspect the ambient word width (`¬ReadsWidth`). -/
theorem not_readsWidth_subroutineCode (U V w : ℕ) : ¬(subroutineCode U V w).ReadsWidth := by
  unfold DSCode.ReadsWidth subroutineCode
  rw [AddressSpace.Code.readsWidth_mapPort]
  exact not_or.mpr ⟨not_readsWidth_initCode U V w, not_readsWidth_resizableAddressSpaceOpCode⟩

/-- `subroutineCodeStandard U V w` does not inspect the ambient word width (`¬ReadsWidth`). -/
theorem not_readsWidth_subroutineCodeStandard (U V w : ℕ) :
    ¬(subroutineCodeStandard U V w).ReadsWidth :=
  DSCode.not_readsWidth_mapSimulates .exactStandard (not_readsWidth_subroutineCode U V w)

/-! ## Section 2: `1 · OPT` Resting and Peak Space Bounds Along Operation Trajectories -/

/-- **`1 · OPT` Resting Word-Footprint Bound (`epochSpaceBound_le_succinctWords`):**
After any admissible prefix `prefOps` reaching `n_t = #(Dictionary.dom s_t)` keys, the resting
`.state` frontier uses at most `Dynamic.succinctWords 1355 441 U V w n_t` words. -/
theorem epochSpaceBound_le_succinctWords {U V w : ℕ}
    (hw : 0 < w) (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V)
    {prefOps : List (Dynamic.Op U)}
    (hvh : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) prefOps) :
    let n_t := (Dictionary.dom ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1).card
    epochSpaceBound U V w prefOps ≤ Dynamic.succinctWords 1355 441 U V w n_t := by
  intro n_t
  have hanc := epochAnchorInv_run hU_pos (epochAnchorInv_empty U) hvh
  have hd := EpochState.dict_run V (EpochState.empty U) prefOps
  rw [epochSpaceBound]
  dsimp only
  rw [hd]
  exact compactedEpochWords_le_succinctWords hw hU hU_pos hV_pos (hd ▸ hanc.1)

/-- **`1 · OPT` Resting Bit-Space Bound (`w_mul_epochSpaceBound_le_bits`):**
After any admissible prefix `prefOps` reaching `n_t` active keys, `w * epochSpaceBound U V w
prefOps ≤ Dynamic.optBits U V n_t + 1355 * n_t * Dynamic.logLogFactor n_t + 442 * w` bits. -/
theorem w_mul_epochSpaceBound_le_bits {U V w : ℕ}
    (hw : 0 < w) (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V)
    {prefOps : List (Dynamic.Op U)}
    (hvh : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) prefOps) :
    let n_t := (Dictionary.dom ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1).card
    w * epochSpaceBound U V w prefOps ≤
      Dynamic.optBits U V n_t + 1355 * n_t * Dynamic.logLogFactor n_t + 442 * w := by
  intro n_t
  calc w * epochSpaceBound U V w prefOps
      ≤ w * Dynamic.succinctWords 1355 441 U V w n_t :=
        Nat.mul_le_mul_left w (epochSpaceBound_le_succinctWords hw hU_pos hU hV_pos hvh)
    _ ≤ Dynamic.optBits U V n_t + 1355 * n_t * Dynamic.logLogFactor n_t + (441 + 1) * w :=
        succinctWords_mul_w_le_bits 1355 441 U V w n_t

/-- Pure specification-level `1 · OPT` stepwise peak-word bound
`Dynamic.succinctWords 2699 888 U V w (max #(dom s) #(dom s'))`. -/
@[expose]
def stepSuccinctPeakWords {U : ℕ} (V w : ℕ) (s : Dictionary.State U) (o : Dynamic.Op U) : ℕ :=
  Dynamic.succinctWords 2699 888 U V w
    (max (Dictionary.dom s).card (Dictionary.dom ((Dynamic.spec U V U).stepFn s o).1).card)

/-- **`1 · OPT` Stepwise Peak Word-Footprint Bound (`epochPeakSpaceBound_le_succinctWords`):**
Across every admissible operation `o` after prefix `prefOps` (including capacity doubling and
halving rebuilds), the intermediate `.state` frontier never exceeds
`stepSuccinctPeakWords V w s_t o = Dynamic.succinctWords 2699 888 U V w (max n_t n_{t+1})` words
(never `2 · OPT`). -/
theorem epochPeakSpaceBound_le_succinctWords {U V w : ℕ}
    (hw : 0 < w) (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V)
    {prefOps : List (Dynamic.Op U)} {o : Dynamic.Op U}
    (hvh : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) prefOps)
    (hval : (Dynamic.spec U V U).valid ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1
      o) :
    epochPeakSpaceBound U V w prefOps o ≤
      stepSuccinctPeakWords V w ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1 o := by
  have hd := EpochState.dict_run V (EpochState.empty U) prefOps
  dsimp only [EpochState.empty] at hd
  rw [epochPeakSpaceBound, stepSuccinctPeakWords, ← hd]
  exact stepExactPeakWords_le_succinctWords hw hU hU_pos hV_pos
    (epochAnchorInv_run hU_pos (epochAnchorInv_empty U) hvh).1 (hd ▸ hval)

/-- **In-Epoch `1 · OPT` Peak Word-Footprint Bound
(`epochPeakSpaceBound_inEpoch_le_succinctWords`):**
On any operation `o` that does not trigger active capacity migration, `epochPeakSpaceBound` is
bounded by `Dynamic.succinctWords 1355 441 U V w (max n_t n_{t+1})` words. -/
theorem epochPeakSpaceBound_inEpoch_le_succinctWords {U V w : ℕ}
    (hw : 0 < w) (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V)
    {prefOps : List (Dynamic.Op U)} {o : Dynamic.Op U}
    (hvh : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) prefOps)
    (hval : (Dynamic.spec U V U).valid ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1 o)
    (hno_mig :
      let st := EpochState.run V (EpochState.empty U) prefOps
      let n := (Dictionary.dom st.dict).card
      (∀ u v, o = .insert u v → n ≠ 0 → ¬(n = st.cap ∧ st.cap < U)) ∧
      (∀ u, o = .delete u → 2 ≤ n → ¬(4 * (n - 1) < st.cap))) :
    let s_t := ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1
    let m := max (Dictionary.dom s_t).card
      (Dictionary.dom ((Dynamic.spec U V U).stepFn s_t o).1).card
    epochPeakSpaceBound U V w prefOps o ≤ Dynamic.succinctWords 1355 441 U V w m := by
  intro s_t m
  have hd := EpochState.dict_run V (EpochState.empty U) prefOps
  dsimp only [epochPeakSpaceBound, EpochState.empty, m, s_t] at hd ⊢
  rw [← hd]
  exact stepExactPeakWords_inEpoch_le_succinctWords hw hU hU_pos hV_pos
    (epochAnchorInv_run hU_pos (epochAnchorInv_empty U) hvh).1 (hd ▸ hval) hno_mig

/-- **`1 · OPT` Stepwise Peak Bit-Space Bound (`w_mul_epochPeakSpaceBound_le_bits`):**
Across every admissible operation `o` after prefix `prefOps`, `w * epochPeakSpaceBound U V w
prefOps o ≤ Dynamic.optBits U V m + 2699 * m * Dynamic.logLogFactor m + 889 * w` bits, where
`m = max n_t n_{t+1}` (never `2 · OPT`). -/
theorem w_mul_epochPeakSpaceBound_le_bits {U V w : ℕ}
    (hw : 0 < w) (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V)
    {prefOps : List (Dynamic.Op U)} {o : Dynamic.Op U}
    (hvh : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) prefOps)
    (hval : (Dynamic.spec U V U).valid ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1
      o) :
    let s_t := ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1
    let m := max (Dictionary.dom s_t).card
      (Dictionary.dom ((Dynamic.spec U V U).stepFn s_t o).1).card
    w * epochPeakSpaceBound U V w prefOps o ≤
      Dynamic.optBits U V m + 2699 * m * Dynamic.logLogFactor m + 889 * w := by
  intro s_t m
  calc w * epochPeakSpaceBound U V w prefOps o
      ≤ w * Dynamic.succinctWords 2699 888 U V w m :=
        Nat.mul_le_mul_left w (epochPeakSpaceBound_le_succinctWords hw hU_pos hU hV_pos hvh hval)
    _ ≤ Dynamic.optBits U V m + 2699 * m * Dynamic.logLogFactor m + (888 + 1) * w :=
        succinctWords_mul_w_le_bits 2699 888 U V w m

private theorem obliviousPeakFits_of_succinctWords_aux {U V w : ℕ}
    (hw : 0 < w) (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V)
    (prefOps remOps : List (Dynamic.Op U))
    (hvh_pref : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) prefOps)
    (hvh_rem : (Dynamic.spec U V U).ValidHistory
      ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1 remOps)
    (hfit : PeakFitsOpSeq (D := Dynamic.spec U V U) w (stepSuccinctPeakWords V w)
      ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1 remOps) :
    ObliviousPeakFits w (epochPeakSpaceBound U V w) prefOps remOps := by
  induction remOps generalizing prefOps with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨hv_o, hvh_os⟩ := hvh_rem
    obtain ⟨hfit_o, hfit_os⟩ := hfit
    have hle := epochPeakSpaceBound_le_succinctWords hw hU_pos hU hV_pos hvh_pref hv_o
    have hrun_app : ((Dynamic.spec U V U).run (Dictionary.empty U) (prefOps ++ [o])).1 =
        ((Dynamic.spec U V U).stepFn
          ((Dynamic.spec U V U).run (Dictionary.empty U) prefOps).1 o).1 :=
      congrArg Prod.fst ((Dynamic.spec U V U).run_append _ _ _)
    exact ⟨hfit_o.of_le hle,
      ih (prefOps ++ [o])
        (((Dynamic.spec U V U).validHistory_append _ _ _).mpr ⟨hvh_pref, hv_o, trivial⟩)
        (hrun_app ▸ hvh_os)
        (hrun_app ▸ hfit_os _ _ ((StateTransitionSpec.HasStepFn.step_iff ..).mpr rfl))⟩

/-- Discharges `ObliviousPeakFits` from the pure `1 · OPT` specification-level `PeakFitsOpSeq`
condition `Fits w (Dynamic.succinctWords 2699 888 U V w (max n_t n_{t+1}))` along `ops`. -/
theorem obliviousPeakFits_of_succinctWords {U V w : ℕ}
    (hw : 0 < w) (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V)
    {ops : List (Dynamic.Op U)}
    (hvh : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) ops)
    (hfit : PeakFitsOpSeq (D := Dynamic.spec U V U) w (stepSuccinctPeakWords V w)
      (Dictionary.empty U) ops) :
    ObliviousPeakFits w (epochPeakSpaceBound U V w) [] ops :=
  obliviousPeakFits_of_succinctWords_aux hw hU_pos hU hV_pos [] ops trivial hvh hfit

/-! ## Section 3: `ObliviousSequenceImpl` Certificates and End-to-End Headline Theorems -/

private abbrev ObliviousInitInv (U V w : ℕ)
    (ν₀ : PMF (LatentState (LatentSeed U) WordRAM.AddressSpace)) : Prop :=
  ∀ t ∈ ν₀.support,
    EpochRep U V w 0 (EpochState.empty U) t.latent (.init (fun () => t.data))

private theorem obliviousImpl_frontier_le {U V w : ℕ}
    {ν : PMF (LatentState (LatentSeed U) WordRAM.AddressSpace)} (hinv : ObliviousInitInv U V w ν)
    {t : LatentState (LatentSeed U) WordRAM.AddressSpace} (ht : t ∈ ν.support) :
    t.data.frontier ≤ epochSpaceBound U V w [] := by
  have hfr := (hinv t ht).compacted_rep.frontier_eq
  dsimp only [EpochState.empty, SData.frontier, AddressSpace.Data.init] at hfr
  rw [Dictionary.dom_empty, Finset.card_empty, Nat.zero_add] at hfr
  rw [hfr, epochSpaceBound_nil]
  rfl

private theorem obliviousImpl_init_exec {U V w : ℕ}
    (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V) (hV : V ≤ 2 ^ w)
    (hfit₀ : Fits w (epochSpaceBound U V w [])) :
    let initSt := callStore (zeroAddressSpace w 0) (WordRAM.AddressSpace.empty w) w 0
    ∃ ν₀ : PMF (LatentState (LatentSeed U) (AddressSpaceStore ThreeAddressSpacePort)),
      CodeExecStore w (subroutineCode U V w).initCode initSt
        (threeAddressSpacePeak (epochSpaceBound U V w []) (WordRAM.AddressSpace.empty w).frontier 0)
        initSteps (ν₀.map LatentState.data) ∧
      ObliviousInitInv U V w (ν₀.map latentStatePort) := by
  intro initSt
  rw [epochSpaceBound_nil] at hfit₀ ⊢
  let x₀ : SData rResize := .init (fun () => zeroAddressSpace w 0)
  have hx₀ : SingleBounded w x₀ :=
    ⟨AddressSpace.Data.bounded_init w (fun () => bounded_zeroAddressSpace w 0), rfl, fits_zero w⟩
  obtain ⟨y, hex_init, hrep_y, _⟩ :=
    initCode_exec (base := 0) hx₀ rfl hU_pos hU hV_pos hV hfit₀
  have hdist1 : CodeExecDist w (initCode U V w) x₀ (fun _ => 8) initSteps (PMF.pure y) :=
    CodeExecDist.of_codeExecPeak hex_init
  have hdist := hdist1.mapPort (σ₂ := AddressSpace.ThreeAddressSpaceSig (.readWrite .full))
    (fun () => ThreeAddressSpacePort.state) (Function.injective_of_subsingleton _)
    (fun () => le_rfl) initSt
  have hinit_eq : x₀.embedPort (fun () => .state) initSt = .init initSt :=
    AddressSpace.Data.ext rfl (embedStore_callStore ..)
  have hpeak_eq := embedPeak_state (zeroAddressSpace w 0) (WordRAM.AddressSpace.empty w) w 8 0
  let yEmb := y.embedPort (fun () => .state) initSt
  refine ⟨PMF.pure ⟨LatentSeed.empty U, yEmb.addressSpaces⟩,
    .of_codeExecDist (by rwa [hinit_eq, hpeak_eq, PMF.pure_map] at hdist) (by simp [yEmb]),
    fun t ht => ?_⟩
  supp_cases ht
  have hst : yEmb.addressSpaces .state = y.addressSpaces () :=
    (Function.injective_of_subsingleton _).extend_apply _ initSt ()
  simpa only [latentStatePort, hst, AddressSpace.Data.init] using
    hrep_y.withRegs (fun _ => fits_zero w) rfl

private theorem obliviousImpl_steps_exec {U V w : ℕ}
    (ops : List (Dynamic.Op U))
    (ν₀ : PMF (LatentState (LatentSeed U) (AddressSpaceStore ThreeAddressSpacePort)))
    (hv_seq : ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U)).ValidOpSeq ops)
    (hfit_ops : ObliviousPeakFits w (epochPeakSpaceBound U V w) [] ops)
    (hinv₀ : ObliviousInitInv U V w (ν₀.map latentStatePort)) :
    ∃ (ν_final : PMF (SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
        (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops : ℝ≥0∞),
      ExecSteps (subroutineCode U V w)
        ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U))
        (LatentSeed U) w w w (epochSpaceBound U V w) (epochPeakSpaceBound U V w)
        (addressSpaceEncode w) (fun _ => 2) addressSpaceDecode [] ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U)).Contract
        ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ ((0 : ℕ) : ℝ≥0∞) + ((ops.map fun _ => resizableCharge + 9).sum : ℝ≥0∞) := by
  have hvh : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) ops :=
    ((Dynamic.spec U V U).validOpSeq_iff_validHistory (Dictionary.empty U) ops).mp hv_seq
  have hr_fit : ReachedEpochsFit V w 0 (EpochState.run V (EpochState.empty U) []) ops :=
    (obliviousPeakFits_iff_reachedEpochsFit [] ops).mp hfit_ops
  let ν_seq₀ : PMF (SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
      (AddressSpaceStore ThreeAddressSpacePort)) := ν₀.map SeqOutcome.ofLatentState
  have hseq_inv₀ : EpochSeqInv V w (EpochState.run V (EpochState.empty U) []) [] ν_seq₀ := by
    refine ⟨fun t ht => ?_, fun hpos => ?_⟩
    · supp_cases ht [ν_seq₀] with ⟨u, hu, rfl⟩
      exact ⟨hinv₀ (latentStatePort u) ((PMF.mem_support_map_iff ..).mpr ⟨u, hu, rfl⟩), rfl⟩
    · dsimp only [EpochState.run, EpochState.empty] at hpos
      rw [Dictionary.dom_empty, Finset.card_empty] at hpos
      exact absurd hpos (Nat.not_lt_zero 0)
  obtain ⟨ν_final, T_ops, hex_steps, hinv_fin, hcost_fin⟩ :=
    resizableAddressSpaceOpCode_steps_expected_amortized (subroutineCode U V w) rfl [] ops ν_seq₀
      hvh hr_fit (epochAnchorInv_empty U) hseq_inv₀
  have hpot₀ : (∑' t, ν_seq₀ t *
      (resizablePotential U w (EpochState.run V (EpochState.empty U) []).cap
        (Dictionary.dom (EpochState.run V (EpochState.empty U) []).dict).card
        (EpochState.run V (EpochState.empty U) []).initCount 0
        (AddressSpace.Data.init (r := rResize) (fun () => t.data .state)) : ℝ≥0∞)) = 0 := by
    dsimp only [EpochState.run, EpochState.empty]
    rw [Dictionary.dom_empty, Finset.card_empty]
    simp [resizablePotential_zero]
  have hcontract : ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U)).Contract
      ops (ν_final.map SeqOutcome.transcript) := by
    rw [(Dynamic.spec U V U).toObliviousSequenceSpec_contract_iff_of_hasStepFn
      (Dictionary.empty U) hvh]
    intro out hout
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp hout
    simpa only [EpochState.run_nil, EpochState.empty, List.nil_append] using (hinv_fin.1 t ht).2
  refine ⟨ν_final, T_ops, hex_steps, hcontract, ?_⟩
  rw [hpot₀, zero_add] at hcost_fin
  simp only [Nat.cast_zero, zero_add, List.map_const', List.sum_replicate, smul_eq_mul]
  exact (le_self_add (a := T_ops)).trans hcost_fin

/-- Reusable `AddressSpace.Randomized.ObliviousSequenceImpl` certificate over `Basis.exact` for the
resizable succinct dynamic dictionary (`initTime = 59`, `initPotential = 0`, constant per-operation
charge `resizableCharge + 9`, resting space `epochSpaceBound`, peak space `epochPeakSpaceBound`).
-/
@[expose]
noncomputable def obliviousImpl {U V w : ℕ}
    (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V) (hV : V ≤ 2 ^ w) :
    ObliviousSequenceImpl (subroutineCode U V w)
      ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U)) w w where
  Latent := LatentSeed U
  spaceBound := epochSpaceBound U V w
  peakSpaceBound := epochPeakSpaceBound U V w
  initFrontier := 0
  initTime := initSteps
  initPotential := 0
  charge := fun _ => resizableCharge + 9
  initInv ν₀ := ∀ t ∈ ν₀.support,
    EpochRep U V w 0 (EpochState.empty U) t.latent (.init (fun () => t.data))
  outWidth := w
  initInput := WordRAM.AddressSpace.empty w
  initOutLen := 0
  encodeOp := addressSpaceEncode w
  outLen := fun _ => 2
  decodeOp := addressSpaceDecode
  initInput_bounded := bounded_zeroAddressSpace w 0
  bounded hinv _ ht := by
    have hb := (hinv _ ht).compacted_rep.bounded
    exact ⟨hb.bdd.2 (), hb.width_eq⟩
  frontier_le hinv _ ht := by exact obliviousImpl_frontier_le hinv ht
  init_exec hfit₀ := by exact obliviousImpl_init_exec hU_pos hU hV_pos hV hfit₀
  steps_exec ops ν₀ hv_seq hfit_ops hinv₀ := by
    exact obliviousImpl_steps_exec ops ν₀ hv_seq hfit_ops hinv₀

/-- Standard-basis (`Basis.standard`) `ObliviousSequenceImpl` certificate obtained via basis
simulation (`ObliviousSequenceImpl.toStandard`). -/
noncomputable abbrev obliviousImplStandard {U V w : ℕ}
    (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V) (hV : V ≤ 2 ^ w) :
    ObliviousSequenceImpl (subroutineCodeStandard U V w)
      ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U)) w w :=
  (obliviousImpl hU_pos hU hV_pos hV).toStandard

/-- **End-to-End Expected-Amortized Resizable Succinct Dictionary (`seq_expected_amortized`):**
For any key universe `0 < U < 2 ^ w`, value range `0 < V ≤ 2 ^ w`, word width `w` with `Fits w 8`,
and oblivious admissible operation sequence `ops` whose `1 · OPT` stepwise peak footprint
`stepSuccinctPeakWords` (`Dynamic.succinctWords 2699 888 U V w (max n_t n_{t+1})`) fits in `w` bits,
`subroutineCode U V w` initializes in `initSteps = 59` steps within `8` `.state` words, executes
`ops` under `AddressSpace.Randomized.ExecSteps`, rests at `.state` frontier at most
`Dynamic.succinctWords 1355 441 U V w n_fin` (`1 · OPT`), reproduces the exact canonical dictionary
transcript, and runs `ops` in post-initialization expected time at most
`ops.length * (resizableCharge + 9)`. -/
theorem seq_expected_amortized {U V w : ℕ} (ops : List (Dynamic.Op U))
    (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V) (hV : V ≤ 2 ^ w)
    (hfit₀ : Fits w 8)
    (hvh : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) ops)
    (hfit_ops : PeakFitsOpSeq (D := Dynamic.spec U V U) w (stepSuccinctPeakWords V w)
      (Dictionary.empty U) ops) :
    let C := obliviousImpl hU_pos hU hV_pos hV
    let n_fin := (Dictionary.dom ((Dynamic.spec U V U).run (Dictionary.empty U) ops).1).card
    ∃ (ν₀ : PMF (LatentState (LatentSeed U) (AddressSpaceStore ThreeAddressSpacePort)))
      (ν_final : PMF (SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
        (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops : ℝ≥0∞),
      CodeExecStore w (subroutineCode U V w).initCode C.initStore C.initPeakBound initSteps
        (ν₀.map LatentState.data) ∧
      ExecSteps (subroutineCode U V w)
        ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U))
        (LatentSeed U) w w w (epochSpaceBound U V w) (epochPeakSpaceBound U V w)
        (addressSpaceEncode w) (fun _ => 2) addressSpaceDecode [] ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (∀ t ∈ ν_final.support,
        (t.data .state).Bounded ∧
        (t.data .state).width = w ∧
        (t.data .state).frontier ≤ Dynamic.succinctWords 1355 441 U V w n_fin ∧
        t.transcript = ((Dynamic.spec U V U).run (Dictionary.empty U) ops).2) ∧
      T_ops ≤ ((ops.length * (resizableCharge + 9) : ℕ) : ℝ≥0∞) := by
  intro C n_fin
  have hw2 : Fits w 2 := by fits
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h => absurd (h ▸ hw2) (by decide)
  have hfit₀' : Fits w C.initPeak := by
    simpa only [C, obliviousImpl, epochSpaceBound_nil] using hfit₀
  obtain ⟨ν₀, ν_final, T_ops, he_init, hex, hfin, hcontract, hcost⟩ :=
    C.seq_expected ops hfit₀'
      (((Dynamic.spec U V U).validOpSeq_iff_validHistory _ _).mpr hvh)
      (obliviousPeakFits_of_succinctWords hw_pos hU_pos hU hV_pos hvh hfit_ops)
  have htr_eq : ∀ t ∈ ν_final.support,
      t.transcript = ((Dynamic.spec U V U).run (Dictionary.empty U) ops).2 := by
    rw [(Dynamic.spec U V U).toObliviousSequenceSpec_contract_iff_of_hasStepFn
      (Dictionary.empty U) hvh] at hcontract
    exact fun t ht => hcontract t.transcript ((PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩)
  have hsp_le := epochSpaceBound_le_succinctWords hw_pos hU_pos hU hV_pos hvh
  refine ⟨ν₀, ν_final, T_ops, he_init, hex, fun t ht => ?_,
    by simpa [C, obliviousImpl, ObliviousSequenceImpl.totalCharge] using hcost⟩
  obtain ⟨hbdd, hw_t, hhi⟩ := hfin t ht
  exact ⟨hbdd, hw_t, hhi.trans hsp_le, htr_eq t ht⟩

/-- **Standard-Basis End-to-End Expected-Amortized Resizable Succinct Dictionary
(`seq_expected_amortized_standard`):**
Transports `seq_expected_amortized` to `Basis.standard` via `Basis.Simulates.exactStandard`. -/
theorem seq_expected_amortized_standard {U V w : ℕ} (ops : List (Dynamic.Op U))
    (hU_pos : 0 < U) (hU : Fits w U) (hV_pos : 0 < V) (hV : V ≤ 2 ^ w)
    (hfit₀ : Fits w 8)
    (hvh : (Dynamic.spec U V U).ValidHistory (Dictionary.empty U) ops)
    (hfit_ops : PeakFitsOpSeq (D := Dynamic.spec U V U) w (stepSuccinctPeakWords V w)
      (Dictionary.empty U) ops) :
    let C := obliviousImplStandard hU_pos hU hV_pos hV
    let n_fin := (Dictionary.dom ((Dynamic.spec U V U).run (Dictionary.empty U) ops).1).card
    ∃ (ν₀ : PMF (LatentState (LatentSeed U) (AddressSpaceStore ThreeAddressSpacePort)))
      (ν_final : PMF (SeqOutcome (LatentSeed U) (Dynamic.Op.Result (U := U))
        (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops : ℝ≥0∞),
      CodeExecStore w (subroutineCodeStandard U V w).initCode C.initStore C.initPeakBound initSteps
        (ν₀.map LatentState.data) ∧
      ExecSteps (subroutineCodeStandard U V w)
        ((Dynamic.spec U V U).toObliviousSequenceSpec (Dictionary.empty U))
        (LatentSeed U) w w w (epochSpaceBound U V w) (epochPeakSpaceBound U V w)
        (addressSpaceEncode w) (fun _ => 2) addressSpaceDecode [] ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (∀ t ∈ ν_final.support,
        (t.data .state).Bounded ∧
        (t.data .state).width = w ∧
        (t.data .state).frontier ≤ Dynamic.succinctWords 1355 441 U V w n_fin ∧
        t.transcript = ((Dynamic.spec U V U).run (Dictionary.empty U) ops).2) ∧
      T_ops ≤ ((ops.length * (resizableCharge + 9) : ℕ) : ℝ≥0∞) := by
  intro C n_fin
  obtain ⟨ν₀, ν_final, T_ops, he_init, hex, hfin, hcost⟩ :=
    seq_expected_amortized ops hU_pos hU hV_pos hV hfit₀ hvh hfit_ops
  exact ⟨ν₀, ν_final, T_ops, he_init.mapSimulates .exactStandard,
    hex.mono_step (CodeExecStore.mapSimulates .exactStandard), hfin, hcost⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Call
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Tactic.Fits

/-!
# Runtime-length header-at-cell-0 address space concatenation

This module packs a non-resizable prefix address space and a suffix address space (read-only, fixed,
or resizable) into a single backing port `tHost : ι` by reusing `AddressSpaceAdapter.fixedSlice`,
`AddressSpaceAdapter.tailSlice`, `AddressSpaceAdapter.passthrough`, and the adapter-lowering API of
`CslibFrontier.Computability.WordRAM.AddressSpace.Call`.

On the backing port `tHost`, cell `0` stores the runtime prefix length `L`, cells `[1, 1 + L)` host
the prefix port `none : Option ι` of mode `mPre ≤ .readWrite .fixed`, cells `[1 + L, frontier)` host
the suffix port `some tHost` of mode `σ tHost`, and `concatAdapters` delegates each other port
`some i` (`i ≠ tHost`) to a caller-supplied adapter (`concatCallCode` passes `passthrough`).
Both concatenated banks share `tHost`'s cell width, and storing `L` in cell `0`
requires `Fits width L`. Because cell `0` lies outside both slices' owned regions, `CallFrame`
preserves the header automatically across every call.

A 3-instruction prologue (`concatPrologue`) loads `L` from cell `0` and populates `rOne = 1`,
`rLen = L`, and `rTail = 1 + L` from `rOne = 0`, enabling `concatCallCodeWrappedSim` to lift any
structured program over `concatSig σ mPre` from `State.init` with `cPre = 3`, `c = 3`, `q = 0`, and
`cHalt = 1` (and `StepSimCore.IsSingleRand`). For initialization, `concatInitPrefix` runs a
single-port prefix builder through `tailSlice` on `[1, frontier)` in either `ResizeMode.full` or
`ResizeMode.fixed` mode, writes `pre.frontier` to cell `0`, sets up `rOne`, `rLen`, and `rTail`,
and clears `regMap rOut`, returning a `DetReach` trace so callers may follow it with either
`concatAdapters` or a custom adapter map.

All port-indexed declarations are universe-polymorphic in `ι : Type*`. This module is original
library infrastructure and does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.AddressSpace.concatSig`: extend `σ : AddressSpaceSig ι` to `Option ι` with prefix
  mode `mPre` at `none` and `σ i` at `some i`.
* `Cslib.WordRAM.AddressSpace.HasConcatHeader`, `Cslib.WordRAM.AddressSpace.concatBank`: cell-`0`
  header predicate and `prependBank`-based concatenation (with interface `@[simp]` lemmas
  `concatBank_width`, `concatBank_frontier`, and `dropBank_concatBank`).
* `Cslib.WordRAM.AddressSpace.ConcatRegs`: register layout embedding `r_c` callee registers and four
  pairwise-distinct auxiliary registers into `r_p` caller registers, permitting `r_p > r_c + 4`.
* `Cslib.WordRAM.AddressSpace.concatAdapters`: adapter family combining `fixedSlice`, `tailSlice`
  (sharing `rTmp`), and a caller-supplied adapter family for ports `i ≠ tHost`.
* `Cslib.WordRAM.AddressSpace.concatPrologue`, `Cslib.WordRAM.AddressSpace.concatCallCode`:
  3-instruction header-loading prologue (with interface `@[simp]` lemma `concatPrologue_size`) and
  wrapped structured call.
* `Cslib.WordRAM.AddressSpace.ConcatExitRel`,
  `Cslib.WordRAM.AddressSpace.concatCallCodeWrappedSim`: named exit-store relation and computable
  `WrappedSim` certificate for `concatCallCode`.
* `Cslib.WordRAM.AddressSpace.concatInitPrefix`: structured prefix-initialization code for backing
  ports satisfying `.readWrite rm ≤ σ tHost`.

## Main results

* `Cslib.WordRAM.AddressSpace.hasConcatHeader_concatBank`,
  `Cslib.WordRAM.AddressSpace.HasConcatHeader.concatBank_slice_dropBank`,
  `Cslib.WordRAM.AddressSpace.Bounded.concatBank`,
  `Cslib.WordRAM.AddressSpace.slice_concatBank_left`,
  `Cslib.WordRAM.AddressSpace.slice_concatBank_right`: header, reconstruction, boundedness, and
  left/right slice-extraction laws for `concatBank`.
* `Cslib.WordRAM.AddressSpace.concatAdapters_valid`,
  `Cslib.WordRAM.AddressSpace.concatAdapters_notReadsWidth`,
  `Cslib.WordRAM.AddressSpace.concatAdapters_maxSteps`,
  `Cslib.WordRAM.AddressSpace.concatAdapters_headroom`,
  `Cslib.WordRAM.AddressSpace.concatAdapters_host_frontier_le`,
  `Cslib.WordRAM.AddressSpace.concatAdapters_host_exit`,
  `Cslib.WordRAM.AddressSpace.concatAdapters_entry`: validity, `AddressSpaceAdapter.NotReadsWidth`,
  declared `maxSteps ≤ 3` bound, headroom, host-frontier/exit, and entry-relation laws for
  `concatAdapters`.
* `Cslib.WordRAM.AddressSpace.concatPrologue_not_readsWidth`,
  `Cslib.WordRAM.AddressSpace.concatPrologue_execPeak`,
  `Cslib.WordRAM.AddressSpace.concatCallCode_not_readsWidth`,
  `Cslib.WordRAM.AddressSpace.concatCallCode_isSingleRand`,
  `Cslib.WordRAM.AddressSpace.ConcatExitRel.dropBank_eq`,
  `Cslib.WordRAM.AddressSpace.ConcatExitRel.host_eq_concatBank`: prologue execution,
  `¬Code.ReadsWidth` guarantees, single-`rand` property of `concatCallCodeWrappedSim`, and
  bounded-store exit identities.
* `Cslib.WordRAM.AddressSpace.concatInitPrefix_not_readsWidth`,
  `Cslib.WordRAM.AddressSpace.concatInitPrefix_detReach`: preservation of `¬Code.ReadsWidth` and
  zero-suffix-preserving `DetReach` specification for `concatInitPrefix`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

open Cslib.Program (Contains)
open Cslib.WordRAM.RegisterReduce (exactAdditive not_readsWidth_exactAdditive)

/-! ## Signature and storage layout -/

/-- Extend signature `σ` with a prefix-bank port `none` of mode `mPre`, keeping every existing port
`i` at `some i` with mode `σ i`. -/
@[expose] def concatSig {ι : Type*} (σ : AddressSpaceSig ι) (mPre : AddressSpaceMode) :
    AddressSpaceSig (Option ι)
  | none => mPre
  | some i => σ i

/-- Address space `b` carries a runtime-length concatenation header `L` at cell `0`, reserving
`[1, 1 + L)` for the prefix bank and `[1 + L, b.frontier)` for the suffix bank. -/
@[expose] def HasConcatHeader (L : ℕ) (b : AddressSpace) : Prop :=
  1 + L ≤ b.frontier ∧ b.mem 0 = L

/-- Concatenate `pre` and `tail` into a single address space of cell width `tail.width` using the
header-at-cell-`0` layout: cell `0` stores `pre.frontier`, `[1, 1 + pre.frontier)` stores the live
cells of `pre`, and `[1 + pre.frontier, 1 + pre.frontier + tail.frontier)` stores `tail`. Both
`pre.width` and cells of `pre` at or above `pre.frontier` are ignored. -/
@[expose] def concatBank (pre tail : AddressSpace) : AddressSpace :=
  prependBank (Fin.cons pre.frontier fun j : Fin pre.frontier => pre.mem j.val) tail

/-- `concatBank` preserves the cell width of `tail`. -/
@[simp] theorem concatBank_width (pre tail : AddressSpace) :
    (concatBank pre tail).width = tail.width :=
  rfl

/-- `concatBank` allocates `1 + pre.frontier + tail.frontier` cells. -/
@[simp] theorem concatBank_frontier (pre tail : AddressSpace) :
    (concatBank pre tail).frontier = 1 + pre.frontier + tail.frontier := by
  dsimp only [concatBank, prependBank]
  omega

/-- `concatBank pre tail` carries header `pre.frontier` at cell `0`. -/
theorem hasConcatHeader_concatBank (pre tail : AddressSpace) :
    HasConcatHeader pre.frontier (concatBank pre tail) := by
  refine ⟨?_, ?_⟩
  · rw [concatBank_frontier]
    omega
  · simpa [concatBank, prependBank] using
      prependMem_lt (Fin.cons pre.frontier fun j : Fin pre.frontier => pre.mem j.val)
        tail.mem (0 : Fin (pre.frontier + 1))

/-- `concatBank pre tail` is bounded when `tail` is bounded, every live cell of `pre` fits in
`tail.width` bits, and the header length `pre.frontier` fits in `tail.width` bits. -/
theorem Bounded.concatBank {pre tail : AddressSpace} (htail : tail.Bounded)
    (hpre : ∀ a < pre.frontier, Fits tail.width (pre.mem a))
    (hfit : Fits tail.width pre.frontier) :
    (concatBank pre tail).Bounded :=
  htail.prependBank fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hfit
    · simpa using hpre i.val i.isLt

/-- Slicing `[1, 1 + pre.frontier)` out of `concatBank pre tail` recovers `pre` when `pre` shares
`tail.width` and is zero at and above its frontier. -/
theorem slice_concatBank_left {pre tail : AddressSpace} (hw : pre.width = tail.width)
    (hzero : ∀ a, pre.frontier ≤ a → pre.mem a = 0) :
    (concatBank pre tail).slice 1 pre.frontier = pre := by
  rw [concatBank, slice_prependBank_of_le _ tail (by omega)]
  refine AddressSpace.ext hw.symm rfl (funext fun i => ?_)
  dsimp only
  split_ifs with hi
  · have hidx : (⟨1 + i, by omega⟩ : Fin (pre.frontier + 1)) = (⟨i, hi⟩ : Fin pre.frontier).succ :=
      Fin.ext (Nat.add_comm 1 i)
    rw [hidx, Fin.cons_succ]
  · exact (hzero i (Nat.le_of_not_lt hi)).symm

/-- Dropping the `1 + pre.frontier` header and prefix cells from `concatBank pre tail` recovers
`tail`. -/
@[simp] theorem dropBank_concatBank (pre tail : AddressSpace) :
    dropBank (1 + pre.frontier) (concatBank pre tail) = tail := by
  rw [Nat.add_comm 1 pre.frontier]
  exact dropBank_prependBank _ tail

/-- Slicing `[1 + pre.frontier, 1 + pre.frontier + tail.frontier)` out of `concatBank pre tail`
recovers `tail` when `tail` is zero at and above its frontier. -/
theorem slice_concatBank_right (pre : AddressSpace) {tail : AddressSpace}
    (hzero : ∀ a, tail.frontier ≤ a → tail.mem a = 0) :
    (concatBank pre tail).slice (1 + pre.frontier) tail.frontier = tail := by
  rw [Nat.add_comm 1 pre.frontier]
  exact slice_prependBank_right _ hzero

/-- Any address space carrying header `L` at cell `0` equals the concatenation of its prefix slice
`[1, 1 + L)` and `dropBank (1 + L) b`. -/
theorem HasConcatHeader.concatBank_slice_dropBank {L : ℕ} {b : AddressSpace}
    (h : HasConcatHeader L b) :
    concatBank (b.slice 1 L) (dropBank (1 + L) b) = b := by
  obtain ⟨hle, h0⟩ := h
  have hfr : (b.slice 1 L).frontier = L := by
    dsimp only [slice]
    omega
  refine AddressSpace.ext rfl ?_ (funext fun a => ?_)
  · rw [concatBank_frontier, hfr]
    dsimp only [dropBank]
    omega
  · dsimp only [concatBank, prependBank, prependMem, dropBank]
    split_ifs with ha
    · cases a with
      | zero =>
        rw [show (⟨0, ha⟩ : Fin ((b.slice 1 L).frontier + 1)) = 0 from rfl, Fin.cons_zero, hfr, h0]
      | succ i =>
        have hi : i < (b.slice 1 L).frontier := by omega
        rw [show (⟨i + 1, ha⟩ : Fin ((b.slice 1 L).frontier + 1)) = (⟨i, hi⟩ : Fin _).succ from rfl,
          Fin.cons_succ]
        simp [slice, show i < L by omega, show i + 1 < b.frontier by omega, Nat.add_comm 1 i]
    · exact congrArg b.mem (by omega)

/-! ## Register layout and adapter family -/

/-- Register layout embedding `r_c` callee registers and four pairwise-distinct auxiliary registers
into `r_p` caller registers for header-at-cell-`0` concatenation. The caller may hold additional
registers beyond `r_c + 4` (for instance, parameters of an extra `fixedSlice` adapter). -/
structure ConcatRegs (r_c r_p : ℕ) where
  /-- Injective embedding of callee registers into caller registers. -/
  regMap : Fin r_c → Fin r_p
  /-- Parameter register holding the prefix base `1` (must be `0` on entry to `concatPrologue`). -/
  rOne : Fin r_p
  /-- Parameter register holding the runtime prefix length `L`. -/
  rLen : Fin r_p
  /-- Parameter register holding the suffix base `1 + L` (must be `0` on entry to
  `concatInitPrefix`). -/
  rTail : Fin r_p
  /-- Scratch register shared by the prefix `fixedSlice` and suffix `tailSlice` adapters. -/
  rTmp : Fin r_p
  /-- Distinct callee registers occupy distinct caller registers. -/
  regMap_inj : Function.Injective regMap
  /-- The four auxiliary registers are pairwise distinct. -/
  aux_nodup : ([rOne, rLen, rTail, rTmp] : List (Fin r_p)).Nodup
  /-- No mapped callee register collides with any of the four auxiliary registers. -/
  disjoint_aux : ∀ c : Fin r_c, regMap c ∉ ([rOne, rLen, rTail, rTmp] : List (Fin r_p))

private theorem ConcatRegs.ne_all {r_c r_p : ℕ} (regs : ConcatRegs r_c r_p) :
    regs.rOne ≠ regs.rLen ∧ regs.rOne ≠ regs.rTail ∧ regs.rOne ≠ regs.rTmp ∧
      regs.rLen ≠ regs.rTail ∧ regs.rLen ≠ regs.rTmp ∧ regs.rTail ≠ regs.rTmp := by
  have h := regs.aux_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  rcases h with ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem ConcatRegs.regMap_ne_all {r_c r_p : ℕ} (regs : ConcatRegs r_c r_p) (c : Fin r_c) :
    regs.regMap c ≠ regs.rOne ∧ regs.regMap c ≠ regs.rLen ∧
      regs.regMap c ≠ regs.rTail ∧ regs.regMap c ≠ regs.rTmp := by
  simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using regs.disjoint_aux c

/-- Adapter family mapping `concatSig σ mPre` onto `σ`: `none` is a `fixedSlice`
`[regs.rOne, regs.rOne + regs.rLen)` on `tHost`, `some tHost` is a `tailSlice`
`[regs.rTail, frontier)` on `tHost` (sharing `regs.rTmp`), and every other `some i` uses
`other i hi`. -/
@[expose] def concatAdapters {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r_c r_p : ℕ} (tHost : ι) (mPre : AddressSpaceMode) (hmPre : mPre ≤ .readWrite .fixed)
    (hcompat : mPre ≤ σ tHost) (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
    (other : ∀ i, i ≠ tHost → AddressSpaceAdapter σ (σ i) B r_p) :
    ∀ p : Option ι, AddressSpaceAdapter σ (concatSig σ mPre p) B r_p
  | none =>
    AddressSpaceAdapter.fixedSlice tHost mPre hmPre hcompat φ regs.rOne regs.rLen regs.rTmp
      (by exact regs.ne_all.2.2.1) (by exact regs.ne_all.2.2.2.2.1)
  | some i =>
    if h : i = tHost then
      AddressSpaceAdapter.tailSlice tHost (σ i) (congrArg σ h).le φ regs.rTail regs.rTmp
        (by exact regs.ne_all.2.2.2.2.2)
    else
      other i h

section ConcatAdapters

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p : ℕ}
  (tHost : ι) (mPre : AddressSpaceMode) (hmPre : mPre ≤ .readWrite .fixed)
  (hcompat : mPre ≤ σ tHost) (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
  (other : ∀ i, i ≠ tHost → AddressSpaceAdapter σ (σ i) B r_p)

/-- `concatAdapters` satisfies `AdaptersValid` whenever the prefix slice ends at or before
`initRegs regs.rTail` and each non-host adapter targets `i`, uses at most `regs.rTmp` as scratch,
and keeps its parameter registers disjoint from `Set.range regs.regMap` and `regs.rTmp`. -/
theorem concatAdapters_valid {initRegs : Fin r_p → ℕ}
    (hsep : initRegs regs.rOne + initRegs regs.rLen ≤ initRegs regs.rTail)
    (hoth_tgt : ∀ i hi, (other i hi).target = i)
    (hoth_scr : ∀ i hi {r}, r ∈ (other i hi).scratch → r = regs.rTmp)
    (hoth_par : ∀ i hi {r}, r ∈ (other i hi).paramRegs →
      r ∉ Set.range regs.regMap ∧ r ≠ regs.rTmp) :
    AdaptersValid (concatAdapters tHost mPre hmPre hcompat φ regs other) regs.regMap initRegs := by
  let ad := concatAdapters tHost mPre hmPre hcompat φ regs other
  obtain ⟨_, _, h1m, _, hLm, hTm⟩ := regs.ne_all
  have hscr : ∀ (p : Option ι) {r : Fin r_p}, r ≠ regs.rTmp → r ∉ (ad p).scratch := by
    rintro (_ | i) r hr
    · exact hr
    · by_cases hi : i = tHost
      · simp [ad, concatAdapters, hi, AddressSpaceAdapter.tailSlice, hr]
      · simp only [ad, concatAdapters, hi, ↓reduceDIte]
        exact fun h => hr (hoth_scr i hi h)
  have htgt (i : ι) : (ad (some i)).target = i := by
    by_cases hi : i = tHost <;>
      simp [ad, concatAdapters, hi, AddressSpaceAdapter.tailSlice, hoth_tgt]
  have hns (j : ι) (idx : ℕ) (ht : (ad none).target = (ad (some j)).target) :
      ¬((ad none).owns initRegs idx ∧ (ad (some j)).owns initRegs idx) := by
    have hj : j = tHost := (htgt j).symm.trans ht.symm
    subst hj
    rintro ⟨hp, hq⟩
    simp only [ad, concatAdapters, ↓reduceDIte, AddressSpaceAdapter.fixedSlice,
      AddressSpaceAdapter.tailSlice] at hp hq
    omega
  refine ⟨regs.regMap_inj, fun p c => hscr p (regs.regMap_ne_all c).2.2.2, fun p c => ?_,
    fun p q r hr => hscr q ?_, fun p q hpq _ ht idx ⟨hp, hq⟩ => ?_⟩
  · obtain ⟨hc1, hcL, hcT, _⟩ := regs.regMap_ne_all c
    cases p with
    | none => simp [concatAdapters, AddressSpaceAdapter.fixedSlice, hc1, hcL]
    | some i =>
      by_cases hi : i = tHost
      · simp [concatAdapters, hi, AddressSpaceAdapter.tailSlice, hcT]
      · simp only [concatAdapters, hi, ↓reduceDIte]
        exact fun h => (hoth_par i hi h).1 ⟨c, rfl⟩
  · cases p with
    | none =>
      simp only [concatAdapters, AddressSpaceAdapter.fixedSlice, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hr
      exact hr.elim (· ▸ h1m) (· ▸ hLm)
    | some i =>
      by_cases hi : i = tHost
      · simp only [concatAdapters, hi, ↓reduceDIte, AddressSpaceAdapter.tailSlice,
          Set.mem_singleton_iff] at hr
        exact hr ▸ hTm
      · simp only [concatAdapters, hi, ↓reduceDIte] at hr
        exact (hoth_par i hi hr).2
  · rcases p with _ | i <;> rcases q with _ | j
    · exact hpq rfl
    · exact hns j idx ht ⟨hp, hq⟩
    · exact hns i idx ht.symm ⟨hq, hp⟩
    · exact hpq (congrArg some ((htgt i).symm.trans (ht.trans (htgt j))))

/-- Every adapter in `concatAdapters` satisfies `AddressSpaceAdapter.NotReadsWidth` when each
non-host adapter does. -/
theorem concatAdapters_notReadsWidth (hoth : ∀ i hi, (other i hi).NotReadsWidth) (p : Option ι) :
    (concatAdapters tHost mPre hmPre hcompat φ regs other p).NotReadsWidth := by
  cases p with
  | none =>
    dsimp only [concatAdapters, concatSig]
    exact AddressSpaceAdapter.fixedSlice_notReadsWidth ..
  | some i =>
    by_cases hi : i = tHost <;> simp only [concatAdapters, concatSig, hi, ↓reduceDIte]
    · exact AddressSpaceAdapter.tailSlice_notReadsWidth ..
    · exact hoth i hi

/-- Every adapter in `concatAdapters` has declared per-operation step bound `maxSteps ≤ 3` when
each non-host adapter does. -/
theorem concatAdapters_maxSteps (hoth : ∀ i hi, (other i hi).maxSteps ≤ 3) (p : Option ι) :
    (concatAdapters tHost mPre hmPre hcompat φ regs other p).maxSteps ≤ 3 := by
  cases p with
  | none => exact le_rfl
  | some i =>
    by_cases hi : i = tHost
    · simp [concatAdapters, hi, AddressSpaceAdapter.tailSlice]
    · simp only [concatAdapters, hi, ↓reduceDIte]
      exact hoth i hi

end ConcatAdapters

/-! ## Header-loading prologue and wrapped call -/

private theorem set_concat_regs {ι : Type*} {r_c r_p : ℕ} (regs : ConcatRegs r_c r_p)
    (x : Data ι r_p) (L : ℕ) :
    let y := ((x.set regs.rLen L).set regs.rOne 1).set regs.rTail (1 + L)
    y.regs regs.rOne = 1 ∧ y.regs regs.rLen = L ∧ y.regs regs.rTail = 1 + L ∧
      (∀ r, r ≠ regs.rOne → r ≠ regs.rLen → r ≠ regs.rTail → y.regs r = x.regs r) ∧
      y.addressSpaces = x.addressSpaces := by
  obtain ⟨h1L, h1T, _, hLT, _, _⟩ := regs.ne_all
  refine ⟨by simp [Data.set, h1T], by simp [Data.set, hLT, h1L.symm], by simp [Data.set],
    fun r h1 hL hT => by simp [Data.set, h1, hL, hT], rfl⟩

/-- Three-instruction prologue loading the header length `L` from cell `0` of `tHost` (assuming
`regs.rOne = 0`), setting `regs.rOne := 1`, and computing `regs.rTail := 1 + L`. -/
def concatPrologue {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p : ℕ}
    (tHost : ι) (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p) : Code σ B r_p :=
  .seq (.op (.load regs.rLen tHost regs.rOne)) <|
  .seq (.op (.const regs.rOne 1)) <|
  .op (exactAddOp φ regs.rTail regs.rOne regs.rLen)

/-- `concatPrologue` assembles to exactly `3` instructions. -/
@[simp] theorem concatPrologue_size {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p : ℕ}
    (tHost : ι) (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p) :
    (concatPrologue (σ := σ) tHost φ regs).size = 3 := by
  simp [concatPrologue]

/-- `concatPrologue` does not read the CPU register width `w`. -/
theorem concatPrologue_not_readsWidth {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis}
    {r_c r_p : ℕ} (tHost : ι) (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p) :
    ¬(concatPrologue (σ := σ) tHost φ regs).ReadsWidth := by
  simp only [concatPrologue, Code.readsWidth_seq, Code.readsWidth_op, not_or]
  exact ⟨id, id, not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩⟩

/-- Starting with `x.regs regs.rOne = 0`, `(x.addressSpaces tHost).read? 0 = some L`, and
`Fits w (1 + L)`, `concatPrologue` finishes in at most `3` steps with exact initial-frontier peaks,
setting `rOne = 1`, `rLen = L`, and `rTail = 1 + L` while leaving all other registers and all
address spaces unchanged. -/
theorem concatPrologue_execPeak {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r_c r_p w L : ℕ} (tHost : ι) (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
    {x : Data ι r_p} (hrOne : x.regs regs.rOne = 0)
    (hread : (x.addressSpaces tHost).read? 0 = some L) (hfit : Fits w (1 + L)) :
    CodeExecPeak w (concatPrologue (σ := σ) tHost φ regs) x
      (fun y pk =>
        y.regs regs.rOne = 1 ∧ y.regs regs.rLen = L ∧ y.regs regs.rTail = 1 + L ∧
        (∀ r, r ≠ regs.rOne → r ≠ regs.rLen → r ≠ regs.rTail → y.regs r = x.regs r) ∧
        y.addressSpaces = x.addressSpaces ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 3 := by
  obtain ⟨h0lt, h0eq⟩ := read?_eq_some.mp hread
  have h1L := regs.ne_all.1
  have hfitL : Fits w L := by fits
  have hfit1 : Fits w 1 := by fits
  let x₁ := x.set regs.rLen L
  let x₂ := x₁.set regs.rOne 1
  have hsum : x₂.regs regs.rOne + x₂.regs regs.rLen = 1 + L := by
    simp [x₂, x₁, Data.set, h1L.symm]
  have hadd : (exactAddOp (σ := σ) φ regs.rTail regs.rOne regs.rLen).eval w x₂ =
      some (x₂.set regs.rTail (1 + L)) := by
    rw [eval_exactAddOp (σ := σ) φ (hsum.symm ▸ hfit), hsum]
  obtain ⟨a, b, c, d, e⟩ := set_concat_regs regs x L
  refine (CodeExecPeak.load (d := regs.rLen) (hrOne.symm ▸ h0lt)
    (by simpa only [hrOne, h0eq] using hfitL)).seq_eq_same (n₂ := 2) (fun _ => le_rfl) ?_
  rw [hrOne, h0eq]
  exact (CodeExecPeak.const hfit1).seq_eq_same (fun _ => le_rfl) <|
    .op hadd ⟨a, b, c, d, e, fun _ => max_self _⟩

/-- Wrap structured callee code over `concatSig σ mPre` with `concatPrologue` and
`adapterMacro` using `concatAdapters`. -/
@[expose] def concatCallCode {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r_c r_p : ℕ} (tHost : ι) (mPre : AddressSpaceMode) (hmPre : mPre ≤ .readWrite .fixed)
    (hcompat : mPre ≤ σ tHost) (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
    (code : Code (concatSig σ mPre) B r_c) : Code σ B r_p :=
  .seq (concatPrologue tHost φ regs)
    ((adapterMacro (concatAdapters tHost mPre hmPre hcompat φ regs
      fun i _ => AddressSpaceAdapter.passthrough i (σ i) le_rfl B r_p) regs.regMap).compileCode
      code)

/-- `concatCallCode` preserves `¬ReadsWidth`. -/
theorem concatCallCode_not_readsWidth {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r_c r_p : ℕ} (tHost : ι) (mPre : AddressSpaceMode)
    (hmPre : mPre ≤ .readWrite .fixed) (hcompat : mPre ≤ σ tHost)
    (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
    {code : Code (concatSig σ mPre) B r_c} (hc : ¬code.ReadsWidth) :
    ¬(concatCallCode tHost mPre hmPre hcompat φ regs code).ReadsWidth := by
  simp only [concatCallCode, Code.readsWidth_seq, not_or]
  exact ⟨concatPrologue_not_readsWidth tHost φ regs,
    adapterMacro_compileCode_not_readsWidth regs.regMap
      (concatAdapters_notReadsWidth tHost mPre hmPre hcompat φ regs _
        fun _ _ => AddressSpaceAdapter.passthrough_notReadsWidth ..) hc⟩

/-- Exit-store relation established by `concatCallCodeWrappedSim` on backing port `tHost` with
prefix mode `mPre`, header length `L`, and initial caller store `st₀`. -/
structure ConcatExitRel {ι : Type*} (tHost : ι) (mPre : AddressSpaceMode) (L : ℕ)
    (st₀ : AddressSpaceStore ι) (fin₁ : AddressSpaceStore (Option ι))
    (fin₂ : AddressSpaceStore ι) : Prop where
  /-- Cell `0` of `fin₂ tHost` still holds `L` and `1 + L ≤ (fin₂ tHost).frontier`. -/
  header : HasConcatHeader L (fin₂ tHost)
  /-- Every caller address space retains its initial cell width. -/
  width_eq : ∀ t, (fin₂ t).width = (st₀ t).width
  /-- Every caller address space remains bounded when it starts bounded. -/
  bounded : ∀ t, (st₀ t).Bounded → (fin₂ t).Bounded
  /-- The prefix slice `[1, 1 + L)` of `fin₂ tHost` equals `fin₁ none`. -/
  prefix_eq : (fin₂ tHost).slice 1 L = fin₁ none
  /-- When `mPre = .readOnly`, the prefix slice `[1, 1 + L)` is unchanged from `st₀ tHost`. -/
  prefix_preserved : mPre = .readOnly → (fin₂ tHost).slice 1 L = (st₀ tHost).slice 1 L
  /-- The suffix slice `[1 + L, frontier)` of `fin₂ tHost` equals `fin₁ (some tHost)`. -/
  tail_eq : (fin₂ tHost).slice (1 + L) ((fin₂ tHost).frontier - (1 + L)) = fin₁ (some tHost)
  /-- Every caller port other than `tHost` equals the corresponding callee port. -/
  other_eq : ∀ i, i ≠ tHost → fin₂ i = fin₁ (some i)

/-- When `st₀ tHost` is bounded, dropping the `1 + L` header and prefix cells from `fin₂ tHost`
equals `fin₁ (some tHost)`. -/
theorem ConcatExitRel.dropBank_eq {ι : Type*} {tHost : ι} {mPre : AddressSpaceMode} {L : ℕ}
    {st₀ fin₂ : AddressSpaceStore ι} {fin₁ : AddressSpaceStore (Option ι)}
    (h : ConcatExitRel tHost mPre L st₀ fin₁ fin₂) (hbd : (st₀ tHost).Bounded) :
    dropBank (1 + L) (fin₂ tHost) = fin₁ (some tHost) :=
  (slice_eq_dropBank (1 + L) (h.bounded tHost hbd).2).symm.trans h.tail_eq

/-- When `st₀ tHost` is bounded, `fin₂ tHost` equals `concatBank (fin₁ none) (fin₁ (some tHost))`.
-/
theorem ConcatExitRel.host_eq_concatBank {ι : Type*} {tHost : ι} {mPre : AddressSpaceMode} {L : ℕ}
    {st₀ fin₂ : AddressSpaceStore ι} {fin₁ : AddressSpaceStore (Option ι)}
    (h : ConcatExitRel tHost mPre L st₀ fin₁ fin₂) (hbd : (st₀ tHost).Bounded) :
    fin₂ tHost = concatBank (fin₁ none) (fin₁ (some tHost)) := by
  rw [← h.prefix_eq, ← h.dropBank_eq hbd, h.header.concatBank_slice_dropBank]

section ConcatSimHelpers

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p w L : ℕ}
  (tHost : ι) (mPre : AddressSpaceMode) (hmPre : mPre ≤ .readWrite .fixed)
  (hcompat : mPre ≤ σ tHost) (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)

private theorem concatPeakMap_mono :
    Monotone (fun (pk : Option ι → ℕ) (t : ι) =>
      if t = tHost then 1 + L + pk (some tHost) else pk (some t)) := by
  intro _ _ hfg t
  dsimp only
  split_ifs
  · exact Nat.add_le_add_left (hfg (some tHost)) _
  · exact hfg (some t)

private theorem concatCallCode_contains_body (code : Code (concatSig σ mPre) B r_c) :
    Contains (concatCallCode tHost mPre hmPre hcompat φ regs code).program
      (concatPrologue (σ := σ) tHost φ regs).size
      (((adapterMacro (concatAdapters tHost mPre hmPre hcompat φ regs
        fun i _ => AddressSpaceAdapter.passthrough i (σ i) le_rfl B r_p) regs.regMap).compileCode
        code).assemble (concatPrologue (σ := σ) tHost φ regs).size) := by
  have hp : Contains (concatCallCode tHost mPre hmPre hcompat φ regs code).program 0
      ((concatCallCode tHost mPre hmPre hcompat φ regs code).assemble 0) :=
    ⟨[], [.halt], rfl, rfl⟩
  simpa only [Nat.zero_add] using contains_seq_right hp

/-- Headroom predicate for `concatAdapters` follows from `Fits w (1 + L + pk (some tHost))` and
headroom on each non-host adapter. -/
theorem concatAdapters_headroom (other : ∀ i, i ≠ tHost → AddressSpaceAdapter σ (σ i) B r_p)
    {initRegs : Fin r_p → ℕ}
    (h1 : initRegs regs.rOne = 1) (hL : initRegs regs.rLen = L)
    (hT : initRegs regs.rTail = 1 + L) {pk : Option ι → ℕ}
    (hfit : Fits w (1 + L + pk (some tHost)))
    (hoth : ∀ i hi, (other i hi).headroom w initRegs (pk (some i))) (p : Option ι) :
    (concatAdapters tHost mPre hmPre hcompat φ regs other p).headroom w initRegs (pk p) := by
  cases p with
  | none =>
    refine Or.inr ?_
    rw [h1, hL]
    exact (Nat.le_add_right _ _).trans hfit.le
  | some i =>
    by_cases hi : i = tHost
    · subst hi
      simpa [concatAdapters, AddressSpaceAdapter.tailSlice, hT] using hfit
    · simp only [concatAdapters, hi, ↓reduceDIte]
      exact hoth i hi

/-- An `AdapterRel` over `concatAdapters` preserves the concatenation header on `tHost`, exposes
the prefix and suffix slices matching `y₁ none` and `y₁ (some tHost)`, and keeps the prefix slice
unchanged when `mPre = .readOnly`. -/
theorem concatAdapters_host_exit (other : ∀ i, i ≠ tHost → AddressSpaceAdapter σ (σ i) B r_p)
    {x₀ y₂ : Data ι r_p} {y₁ : Data (Option ι) r_c}
    (h1 : x₀.regs regs.rOne = 1) (hL : x₀.regs regs.rLen = L) (hT : x₀.regs regs.rTail = 1 + L)
    (hv : AdaptersValid (concatAdapters tHost mPre hmPre hcompat φ regs other) regs.regMap x₀.regs)
    (hoth_tgt : ∀ i hi, (other i hi).target = i)
    (hhdr : HasConcatHeader L (x₀.addressSpaces tHost))
    (hrel : AdapterRel (concatAdapters tHost mPre hmPre hcompat φ regs other) regs.regMap
      x₀ y₁ y₂) :
    HasConcatHeader L (y₂.addressSpaces tHost) ∧
      (y₂.addressSpaces tHost).slice 1 L = y₁.addressSpaces none ∧
      (mPre = .readOnly → (y₂.addressSpaces tHost).slice 1 L = (x₀.addressSpaces tHost).slice 1 L) ∧
      (y₂.addressSpaces tHost).slice (1 + L) ((y₂.addressSpaces tHost).frontier - (1 + L)) =
        y₁.addressSpaces (some tHost) := by
  have hy1 : y₂.regs regs.rOne = 1 :=
    (hrel.frame.param_regs_eq hv none (by simp [concatAdapters,
      AddressSpaceAdapter.fixedSlice])).trans h1
  have hyL : y₂.regs regs.rLen = L :=
    (hrel.frame.param_regs_eq hv none (by simp [concatAdapters,
      AddressSpaceAdapter.fixedSlice])).trans hL
  have hyT : y₂.regs regs.rTail = 1 + L :=
    (hrel.frame.param_regs_eq hv (some tHost) (by simp [concatAdapters,
      AddressSpaceAdapter.tailSlice])).trans hT
  have hfr : 1 + L ≤ (y₂.addressSpaces tHost).frontier := by
    simpa [concatAdapters, AddressSpaceAdapter.tailSlice, hyT] using hrel.inv (some tHost)
  have hnotSome (i : ι) (idx : ℕ) (hlt : idx < 1 + L)
      (ht : (concatAdapters tHost mPre hmPre hcompat φ regs other (some i)).target = tHost)
      (hown : (concatAdapters tHost mPre hmPre hcompat φ regs other (some i)).owns x₀.regs idx) :
      False := by
    by_cases hi : i = tHost
    · simp only [concatAdapters, hi, ↓reduceDIte, AddressSpaceAdapter.tailSlice, hT] at hown
      omega
    · simp only [concatAdapters, hi, ↓reduceDIte, hoth_tgt i hi] at ht
  have hmem0 : (y₂.addressSpaces tHost).mem 0 = L := by
    refine (hrel.frame.unowned_mem_eq tHost 0 fun p _ ht hown => ?_).trans hhdr.2
    cases p with
    | none =>
      simp only [concatAdapters, AddressSpaceAdapter.fixedSlice, h1] at hown
      omega
    | some i => exact hnotSome i 0 (by omega) ht hown
  refine ⟨⟨hfr, hmem0⟩,
    by simpa [concatAdapters, AddressSpaceAdapter.fixedSlice, hy1, hyL] using hrel.views_eq none,
    fun hro => ?_,
    by simpa [concatAdapters, AddressSpaceAdapter.tailSlice, hyT] using
      hrel.views_eq (some tHost)⟩
  have hhdrFr := hhdr.1
  refine AddressSpace.ext (hrel.frame.width_eq tHost) ?_ (funext fun k => ?_)
  · dsimp only [slice]
    omega
  · by_cases hk : k < L
    · simp only [slice, hk, show 1 + k < (y₂.addressSpaces tHost).frontier by omega,
        show 1 + k < (x₀.addressSpaces tHost).frontier by omega, and_self, ↓reduceIte]
      refine hrel.frame.unowned_mem_eq tHost (1 + k) fun p hw ht hown => ?_
      cases p with
      | none => simp [concatSig, hro, AddressSpaceMode.canWrite] at hw
      | some i => exact hnotSome i (1 + k) (by omega) ht hown
    · simp [slice, hk]

/-- An `AdapterRel` over `concatAdapters` bounds the backing host frontier by
`1 + L + (u₁.addressSpaces (some tHost)).frontier`. -/
theorem concatAdapters_host_frontier_le
    (other : ∀ i, i ≠ tHost → AddressSpaceAdapter σ (σ i) B r_p)
    {x₀ u₂ : Data ι r_p} {u₁ : Data (Option ι) r_c} (hT : x₀.regs regs.rTail = 1 + L)
    (hv : AdaptersValid (concatAdapters tHost mPre hmPre hcompat φ regs other) regs.regMap x₀.regs)
    (hrel : AdapterRel (concatAdapters tHost mPre hmPre hcompat φ regs other) regs.regMap
      x₀ u₁ u₂) :
    (u₂.addressSpaces tHost).frontier ≤ 1 + L + (u₁.addressSpaces (some tHost)).frontier := by
  have hyT : u₂.regs regs.rTail = 1 + L :=
    (hrel.frame.param_regs_eq hv (some tHost) (by simp [concatAdapters,
      AddressSpaceAdapter.tailSlice])).trans hT
  have hinv : 1 + L ≤ (u₂.addressSpaces tHost).frontier := by
    simpa [concatAdapters, AddressSpaceAdapter.tailSlice, hyT] using hrel.inv (some tHost)
  have hvf := congrArg AddressSpace.frontier (hrel.views_eq (some tHost))
  simp only [concatAdapters, ↓reduceDIte, AddressSpaceAdapter.tailSlice, hyT, slice,
    Nat.min_self] at hvf
  omega

/-- Introduce `AdapterRel` for `concatAdapters` at entry state `x₀` from host-slice agreement and
view/invariant hypotheses on each non-host adapter. -/
theorem concatAdapters_entry (other : ∀ i, i ≠ tHost → AddressSpaceAdapter σ (σ i) B r_p)
    {x₀ : Data ι r_p} {x₁ : Data (Option ι) r_c}
    (h1 : x₀.regs regs.rOne = 1) (hL : x₀.regs regs.rLen = L) (hT : x₀.regs regs.rTail = 1 + L)
    (hfr : 1 + L ≤ (x₀.addressSpaces tHost).frontier)
    (hregs : ∀ c, x₀.regs (regs.regMap c) = x₁.regs c)
    (hpre : (x₀.addressSpaces tHost).slice 1 L = x₁.addressSpaces none)
    (htail : (x₀.addressSpaces tHost).slice (1 + L) ((x₀.addressSpaces tHost).frontier - (1 + L)) =
      x₁.addressSpaces (some tHost))
    (hoth_v : ∀ i hi, (other i hi).view x₀ = x₁.addressSpaces (some i))
    (hoth_inv : ∀ i hi, (other i hi).inv x₀) :
    AdapterRel (concatAdapters tHost mPre hmPre hcompat φ regs other) regs.regMap x₀ x₁ x₀ := by
  refine AdapterRel.entry hregs (fun p => ?_) (fun p => ?_)
  · cases p with
    | none => simpa only [concatAdapters, AddressSpaceAdapter.fixedSlice, h1, hL] using hpre
    | some i =>
      by_cases hi : i = tHost
      · subst hi
        simpa only [concatAdapters, ↓reduceDIte, AddressSpaceAdapter.tailSlice, hT] using htail
      · simp only [concatAdapters, hi, ↓reduceDIte]
        exact hoth_v i hi
  · cases p with
    | none => exact Or.inr (by simpa only [h1, hL] using hfr)
    | some i =>
      by_cases hi : i = tHost
      · simpa only [concatAdapters, hi, ↓reduceDIte, AddressSpaceAdapter.tailSlice, hT] using hfr
      · simp only [concatAdapters, hi, ↓reduceDIte]
        exact hoth_inv i hi

private theorem concatAdapters_frontier_le {x₀ u₂ : Data ι r_p} {u₁ : Data (Option ι) r_c}
    (hT : x₀.regs regs.rTail = 1 + L)
    (hv : AdaptersValid (concatAdapters tHost mPre hmPre hcompat φ regs
      fun i _ => AddressSpaceAdapter.passthrough i (σ i) le_rfl B r_p) regs.regMap x₀.regs)
    (hrel : AdapterRel (concatAdapters tHost mPre hmPre hcompat φ regs
      fun i _ => AddressSpaceAdapter.passthrough i (σ i) le_rfl B r_p) regs.regMap x₀ u₁ u₂) :
    (fun t => (u₂.addressSpaces t).frontier) ≤
      fun t => if t = tHost then 1 + L + (u₁.addressSpaces (some tHost)).frontier
        else (u₁.addressSpaces (some t)).frontier := by
  intro t
  by_cases ht : t = tHost
  · subst t
    simpa using concatAdapters_host_frontier_le tHost mPre hmPre hcompat φ regs _ hT hv hrel
  · have h := hrel.views_eq (some t)
    simp only [concatAdapters, ht, ↓reduceDIte, AddressSpaceAdapter.passthrough] at h
    simp [ht, h]

private theorem concatCallCode_prologue (code : Code (concatSig σ mPre) B r_c)
    {st₁ : AddressSpaceStore (Option ι)} {st₂ : AddressSpaceStore ι}
    (hhdr : HasConcatHeader L (st₂ tHost)) (hfit : Fits w (1 + L))
    (hpre : (st₂ tHost).slice 1 L = st₁ none)
    (htail : (st₂ tHost).slice (1 + L) ((st₂ tHost).frontier - (1 + L)) = st₁ (some tHost))
    (hother : ∀ i, i ≠ tHost → st₂ i = st₁ (some i)) :
    let x₀ : Data ι r_p :=
      (((Data.init st₂).set regs.rLen L).set regs.rOne 1).set regs.rTail (1 + L)
    ∃ k ≤ 3,
      DetReach w (concatCallCode tHost mPre hmPre hcompat φ regs code).program
        (fun t => (st₂ t).frontier) (.init st₂)
        ⟨(concatPrologue (σ := σ) tHost φ regs).size, x₀⟩ k ∧
      AdapterRel (concatAdapters tHost mPre hmPre hcompat φ regs
        fun i _ => AddressSpaceAdapter.passthrough i (σ i) le_rfl B r_p) regs.regMap x₀
        (.init st₁) x₀ := by
  intro x₀
  obtain ⟨h1, hL, hT, hkeep, _⟩ := set_concat_regs regs (Data.init st₂) L
  have hp0 : Contains (concatCallCode tHost mPre hmPre hcompat φ regs code).program 0
      ((concatCallCode tHost mPre hmPre hcompat φ regs code).assemble 0) :=
    ⟨[], [.halt], rfl, rfl⟩
  have hhdrFr := hhdr.1
  obtain ⟨y, pk, k, hk, _, ⟨hy1, hyL, hyT, hyk, hys, hpk⟩, hdr⟩ :=
    DetReach.of_codeExecPeak (concatPrologue_execPeak (σ := σ) tHost φ regs
      (x := Data.init st₂) rfl (read?_eq_some.mpr ⟨show 0 < (st₂ tHost).frontier by omega, hhdr.2⟩)
      hfit) hp0.append_left
  have hy : y = x₀ := by
    refine Data.ext (funext fun r => ?_) hys
    by_cases hr1 : r = regs.rOne
    · rw [hr1, hy1, h1]
    · by_cases hrL : r = regs.rLen
      · rw [hrL, hyL, hL]
      · by_cases hrT : r = regs.rTail
        · rw [hrT, hyT, hT]
        · rw [hyk r hr1 hrL hrT, hkeep r hr1 hrL hrT]
  rw [Nat.zero_add, hy] at hdr
  refine ⟨k, hk, hdr.mono_peak (fun t => (hpk t).le),
    concatAdapters_entry tHost mPre hmPre hcompat φ regs _ h1 hL hT hhdr.1
      (fun c =>
        let ⟨hc1, hcL, hcT, _⟩ := regs.regMap_ne_all c
        hkeep _ hc1 hcL hcT)
      hpre htail hother (fun _ _ => trivial)⟩

end ConcatSimHelpers

/-- Computable `WrappedSim` for `concatCallCode` starting from `State.init st₂` with `cPre = 3`,
`pkPre = fun t => (st₂ t).frontier`, `sim.c = 3`, `sim.q = 0`, `sim.cHalt = 1`,
`sim.peakOk = fun pk => Fits w (1 + L + pk (some tHost))`,
`sim.peakMap = fun pk t => if t = tHost then 1 + L + pk (some tHost) else pk (some t)`, and
`sim.ExitRel = ConcatExitRel tHost mPre L st₂`. -/
@[expose] def concatCallCodeWrappedSim {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r_c r_p : ℕ} (w L : ℕ) (tHost : ι) (mPre : AddressSpaceMode)
    (hmPre : mPre ≤ .readWrite .fixed) (hcompat : mPre ≤ σ tHost)
    (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
    (code : Code (concatSig σ mPre) B r_c)
    {st₁ : AddressSpaceStore (Option ι)} {st₂ : AddressSpaceStore ι}
    (hhdr : HasConcatHeader L (st₂ tHost)) (hfit : Fits w (1 + L))
    (hpre : (st₂ tHost).slice 1 L = st₁ none)
    (htail : (st₂ tHost).slice (1 + L) ((st₂ tHost).frontier - (1 + L)) = st₁ (some tHost))
    (hother : ∀ i, i ≠ tHost → st₂ i = st₁ (some i)) :
    WrappedSim w w code.program
      (concatCallCode tHost mPre hmPre hcompat φ regs code).program
      (.init st₁) (.init st₂) :=
  let x₀ : Data ι r_p := (((Data.init st₂).set regs.rLen L).set regs.rOne 1).set regs.rTail (1 + L)
  let ad := concatAdapters tHost mPre hmPre hcompat φ regs
    fun i _ => AddressSpaceAdapter.passthrough i (σ i) le_rfl B r_p
  let p₂ := (concatCallCode tHost mPre hmPre hcompat φ regs code).program
  let pkMap : (Option ι → ℕ) → (ι → ℕ) :=
    fun pk t => if t = tHost then 1 + L + pk (some tHost) else pk (some t)
  let hvalid : AdaptersValid ad regs.regMap x₀.regs := by
    obtain ⟨h1, hL, hT, _⟩ := set_concat_regs regs (Data.init st₂) L
    exact concatAdapters_valid tHost mPre hmPre hcompat φ regs _
      ((congrArg₂ (· + ·) h1 hL).trans hT.symm).le
      (fun _ _ => rfl) (fun _ _ _ => False.elim) (fun _ _ _ => False.elim)
  let hpm : ∀ {u₁ u₂}, AdapterRel ad regs.regMap x₀ u₁ u₂ →
      (fun t => (u₂.addressSpaces t).frontier) ≤ pkMap (fun i => (u₁.addressSpaces i).frontier) :=
    fun hr => by
      obtain ⟨_, _, hT, _⟩ := set_concat_regs regs (Data.init st₂) L
      exact concatAdapters_frontier_le tHost mPre hmPre hcompat φ regs hT hvalid hr
  let MS := adapterMacroSound ad regs.regMap x₀ w 3 (by decide)
    (concatAdapters_maxSteps tHost mPre hmPre hcompat φ regs _
      fun _ _ => show 1 ≤ 3 by decide) hvalid
    pkMap (by exact concatPeakMap_mono tHost) hpm
  let S : SubprogSim w w code.program p₂
      ((concatPrologue (σ := σ) tHost φ regs).size +
        ((adapterMacro ad regs.regMap).compileCode code).size) :=
    MS.toSubprogSim (by exact concatCallCode_contains_body tHost mPre hmPre hcompat φ regs code)
      (fun _ _ => trivial) (fun _ _ _ => trivial)
  let hhr : ∀ {pk : Option ι → ℕ}, Fits w (1 + L + pk (some tHost)) → S.peakOk pk :=
    fun hok => by
      obtain ⟨h1, hL, hT, _⟩ := set_concat_regs regs (Data.init st₂) L
      exact concatAdapters_headroom tHost mPre hmPre hcompat φ regs _ h1 hL hT hok
        fun _ _ => trivial
  let S' := S.toStepSim 1 (ConcatExitRel tHost mPre L st₂) fun {_ y₂} hex _ hfr => by
    obtain ⟨h1, hL, hT, _⟩ := set_concat_regs regs (Data.init st₂) L
    obtain ⟨hhdr', hpre', hro', htail'⟩ :=
      concatAdapters_host_exit tHost mPre hmPre hcompat φ regs _ h1 hL hT hvalid
        (fun _ _ => rfl) hhdr hex
    have hh : p₂[(concatPrologue (σ := σ) tHost φ regs).size +
        ((adapterMacro ad regs.regMap).compileCode code).size]? = some .halt := by
      simp [p₂, Code.program, concatCallCode, ad]
    exact ⟨y₂.addressSpaces, .halt hh ⟨rfl, hfr⟩,
      hhdr', hex.frame.width_eq, hex.frame.bounded, hpre', hro', htail',
      fun i hi => by
        simpa [ad, concatAdapters, hi, AddressSpaceAdapter.passthrough] using hex.views_eq (some i)⟩
  { sim :=
      { S' with
        peakOk := fun pk => Fits w (1 + L + pk (some tHost))
        peakOk_anti := fun hfg hg => hg.of_le (Nat.add_le_add_left (hfg (some tHost)) _)
        cHalt := 1
        det_step := fun hrel hs hok => S.det_step hrel hs (hhr hok)
        rand_step := fun hrel hpc hfit' hok => S.rand_step hrel hpc hfit' (hhr hok)
        halt_step := fun hrel hs hok => S'.halt_step hrel hs (hhr hok) }
    cPre := 3
    pkPre := fun t => (st₂ t).frontier
    prologue := by
      obtain ⟨k, hk, hdr, hrel⟩ :=
        concatCallCode_prologue tHost mPre hmPre hcompat φ regs code hhdr hfit hpre htail hother
      exact ⟨_, k, hk, hdr, MS.blockRel_entry hrel⟩ }

/-- The simulation inside `concatCallCodeWrappedSim` satisfies `StepSimCore.IsSingleRand`. -/
theorem concatCallCode_isSingleRand {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r_c r_p : ℕ} (w L : ℕ) (tHost : ι) (mPre : AddressSpaceMode)
    (hmPre : mPre ≤ .readWrite .fixed) (hcompat : mPre ≤ σ tHost)
    (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
    (code : Code (concatSig σ mPre) B r_c)
    {st₁ : AddressSpaceStore (Option ι)} {st₂ : AddressSpaceStore ι}
    (hhdr : HasConcatHeader L (st₂ tHost)) (hfit : Fits w (1 + L))
    (hpre : (st₂ tHost).slice 1 L = st₁ none)
    (htail : (st₂ tHost).slice (1 + L) ((st₂ tHost).frontier - (1 + L)) = st₁ (some tHost))
    (hother : ∀ i, i ≠ tHost → st₂ i = st₁ (some i)) :
    (concatCallCodeWrappedSim w L tHost mPre hmPre hcompat φ regs code hhdr hfit hpre htail
      hother).sim.IsSingleRand := by
  intro _ _ _ _ hrel hpc hfit' hok
  obtain ⟨h1, hL, hT, _⟩ := set_concat_regs regs (Data.init st₂) L
  let ad := concatAdapters tHost mPre hmPre hcompat φ regs
    fun i _ => AddressSpaceAdapter.passthrough i (σ i) le_rfl B r_p
  let x₀ : Data ι r_p := (((Data.init st₂).set regs.rLen L).set regs.rOne 1).set regs.rTail (1 + L)
  have hvalid : AdaptersValid ad regs.regMap x₀.regs :=
    concatAdapters_valid tHost mPre hmPre hcompat φ regs _
      ((congrArg₂ (· + ·) h1 hL).trans hT.symm).le
      (fun _ _ => rfl) (fun _ _ _ => False.elim) (fun _ _ _ => False.elim)
  have hpm : ∀ {u₁ u₂}, AdapterRel ad regs.regMap x₀ u₁ u₂ →
      (fun t => (u₂.addressSpaces t).frontier) ≤
        fun t => if t = tHost then 1 + L + (u₁.addressSpaces (some tHost)).frontier
          else (u₁.addressSpaces (some t)).frontier :=
    fun hr => concatAdapters_frontier_le tHost mPre hmPre hcompat φ regs hT hvalid hr
  exact (adapterMacroSound ad regs.regMap x₀ w 3 (by decide)
      (concatAdapters_maxSteps tHost mPre hmPre hcompat φ regs _
      fun _ _ => show 1 ≤ 3 by decide) hvalid
      (fun pk t => if t = tHost then 1 + L + pk (some tHost) else pk (some t))
      (concatPeakMap_mono tHost) hpm).toSubprogSim_isSingleRand
    (concatCallCode_contains_body tHost mPre hmPre hcompat φ regs code)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (adapterMacro_singleRand (dilation := 3) ad regs.regMap (by decide) hvalid hpm)
    hrel hpc hfit' (concatAdapters_headroom tHost mPre hmPre hcompat φ regs _ h1 hL hT hok
      fun _ _ => trivial)

/-! ## Prefix initialization -/

/-- Structured prefix-initialization code for a concatenated bank on `tHost` (with
`.readWrite rm ≤ σ tHost`). In `ResizeMode.full`, grows one zero-filled header cell at `tHost`
(using `regs.rTmp`). In `ResizeMode.fixed`, skips growth. Then sets `regs.rOne := 1`, runs
`buildPre` through a `tailSlice` on `[1, frontier)` (preserving caller-populated `regs.regMap`
registers), stores `regs.regMap rOut` into cell `0` (assuming `regs.rTail = 0`), copies it to
`regs.rLen`, sets `regs.rTail := 1 + regs.rLen`, and clears `regs.regMap rOut` to `0`. -/
def concatInitPrefix {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r_c r_p : ℕ} (tHost : ι) (rm : ResizeMode) (ht : .readWrite rm ≤ σ tHost)
    (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
    (buildPre : Code (fun _ : Unit => .readWrite rm) B r_c) (rOut : Fin r_c) : Code σ B r_p :=
  let reserve : Code σ B r_p :=
    if h : rm = .full then .op (.grow regs.rTmp tHost (ht.2.1 (h ▸ rfl))) else .skip
  let tailAd : ∀ _ : Unit, AddressSpaceAdapter σ (.readWrite rm) B r_p :=
    fun _ => AddressSpaceAdapter.tailSlice tHost (.readWrite rm) ht φ
      regs.rOne regs.rTmp regs.ne_all.2.2.1
  .seq (.seq reserve (.op (.const regs.rOne 1))) <|
  .seq ((adapterMacro tailAd regs.regMap).compileCode buildPre) <|
  .seq (.op (.store tHost (ht.1 rfl) regs.rTail (regs.regMap rOut))) <|
  .seq (.op (.copy regs.rLen (regs.regMap rOut))) <|
  .seq (.op (exactAddOp φ regs.rTail regs.rOne regs.rLen)) <|
  .op (.const (regs.regMap rOut) 0)

/-- `concatInitPrefix` preserves `¬ReadsWidth`. -/
theorem concatInitPrefix_not_readsWidth {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r_c r_p : ℕ} (tHost : ι) (rm : ResizeMode) (ht : .readWrite rm ≤ σ tHost)
    (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
    {buildPre : Code (fun _ : Unit => .readWrite rm) B r_c} (rOut : Fin r_c)
    (hc : ¬buildPre.ReadsWidth) :
    ¬(concatInitPrefix tHost rm ht φ regs buildPre rOut).ReadsWidth := by
  have hbody := adapterMacro_compileCode_not_readsWidth
    (adapters := fun _ : Unit => AddressSpaceAdapter.tailSlice (σ_p := σ) tHost (.readWrite rm)
      ht φ regs.rOne regs.rTmp regs.ne_all.2.2.1)
    regs.regMap (fun _ => AddressSpaceAdapter.tailSlice_notReadsWidth ..) hc
  cases rm <;>
    simp only [concatInitPrefix, reduceCtorEq, ↓reduceDIte, Code.readsWidth_seq,
      Code.readsWidth_op, Code.readsWidth_skip, not_or, not_false_eq_true, true_and]
  · exact ⟨id, hbody, id, id, not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩, id⟩
  · exact ⟨⟨id, id⟩, hbody, id, id, not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩, id⟩

private theorem concatInit_reserve_exec {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {B : Basis} {r_c r_p w sw initFr L : ℕ} (tHost : ι) (rm : ResizeMode)
    (ht : .readWrite rm ≤ σ tHost) (regs : ConcatRegs r_c r_p) {x : Data ι r_p}
    (hhost : x.addressSpaces tHost =
      ⟨sw, if rm = .full then initFr else 1 + L + initFr, fun _ => 0⟩)
    (hfit : Fits w (1 + if rm = .full then initFr else L + initFr)) :
    CodeExecPeak (σ := σ) (B := B) w
      (.seq (if h : rm = .full then .op (.grow regs.rTmp tHost (ht.2.1 (h ▸ rfl))) else .skip)
        (.op (.const regs.rOne 1)))
      x (fun y pk =>
        y.addressSpaces tHost =
          ⟨sw, 1 + (if rm = .full then initFr else L + initFr), fun _ => 0⟩ ∧
        (∀ t, t ≠ tHost → y.addressSpaces t = x.addressSpaces t) ∧
        y.regs regs.rOne = 1 ∧
        (∀ r, r ≠ regs.rOne → r ≠ regs.rTmp → y.regs r = x.regs r) ∧
        ∀ t, pk t ≤ if t = tHost then 1 + (if rm = .full then initFr else L + initFr)
          else (x.addressSpaces t).frontier)
      ((if rm = .full then 1 else 0) + 1) := by
  have hfit1 : Fits w 1 := by fits
  cases rm with
  | full =>
    simp only [↓reduceIte, ↓reduceDIte] at hhost hfit ⊢
    have hfitG : Fits w ((x.addressSpaces tHost).frontier + 1) := by
      simpa [hhost, Nat.add_comm] using hfit
    refine CodeExecPeak.grow_seq hfitG ((CodeExecPeak.const hfit1).mono ?_ le_rfl)
    rintro _ pk ⟨rfl, hpk⟩
    refine ⟨?_, fun t hne => by simp [Data.set, Data.setAddressSpace, hne],
      by simp [Data.set], fun r h1 hm => by simp [Data.set, Data.setAddressSpace, h1, hm],
      fun t => by
        by_cases hte : t = tHost <;>
          simp [hte, hpk, Data.set, Data.setAddressSpace, hhost, Nat.add_comm]⟩
    simp only [Data.set, Data.setAddressSpace, Function.update_self, hhost]
    exact AddressSpace.ext rfl (Nat.add_comm _ 1) (Function.update_eq_self _ _)
  | fixed =>
    simp only [reduceCtorEq, ↓reduceIte, ↓reduceDIte] at hhost ⊢
    refine (CodeExecPeak.skip ⟨rfl, fun _ => le_rfl⟩).seq_eq_le
      ((CodeExecPeak.const hfit1).mono ?_ le_rfl)
    rintro _ pk ⟨rfl, hpk⟩
    refine ⟨by simpa [Data.set, Nat.add_assoc] using hhost, fun _ _ => rfl, by simp [Data.set],
      fun r h1 _ => by simp [Data.set, h1], fun t => ?_⟩
    by_cases hte : t = tHost <;> simp [hte, hpk, hhost, Nat.add_assoc]

private theorem concatInit_bank_eq {b pre : AddressSpace} {sw initFr : ℕ}
    (hbd : b.Bounded) (hw : b.width = sw) (hfr1 : 1 ≤ b.frontier)
    (hslice : b.slice 1 (b.frontier - 1) =
      prependBank (fun j : Fin pre.frontier => pre.mem j.val) ⟨sw, initFr, fun _ => 0⟩) :
    (⟨b.width, b.frontier, Function.update b.mem 0 pre.frontier⟩ : AddressSpace) =
      concatBank pre ⟨sw, initFr, fun _ => 0⟩ := by
  have hdrop := (slice_eq_dropBank 1 hbd.2).symm.trans hslice
  have hfr : b.frontier - 1 = initFr + pre.frontier := congrArg AddressSpace.frontier hdrop
  refine AddressSpace.ext hw ?_ (funext fun a => ?_)
  · rw [concatBank_frontier]
    dsimp only
    omega
  · cases a with
    | zero =>
      simpa [Function.update_self] using
        (hasConcatHeader_concatBank pre ⟨sw, initFr, fun _ => 0⟩).2.symm
    | succ i =>
      have hm : b.mem (i + 1) =
          prependMem (fun j : Fin pre.frontier => pre.mem j.val) (fun _ => 0) i :=
        congrFun (congrArg AddressSpace.mem hdrop) i
      simp only [Function.update_of_ne (Nat.succ_ne_zero i), hm, concatBank, prependBank,
        prependMem]
      by_cases hi : i < pre.frontier
      · simp only [hi, Nat.succ_lt_succ hi, ↓reduceDIte]
        exact (Fin.cons_succ (α := fun _ => ℕ) pre.frontier
          (fun j : Fin pre.frontier => pre.mem j.val) ⟨i, hi⟩).symm
      · simp [hi]

/-- Zero-suffix-preserving `DetReach` specification for `concatInitPrefix`. Starting from a
zero-filled `tHost` of length `initFr` (`ResizeMode.full`) or `1 + pre.frontier + initFr`
(`ResizeMode.fixed`) with `x.regs regs.rTail = 0`, if `buildPre` transforms the zero-filled suffix
into `prependBank (fun j => pre.mem j.val) ⟨sw, initFr, fun _ => 0⟩` while leaving `pre.frontier` in
`rOut`, zeroing all other callee registers, and keeping peak at most `pkPre` within `T_pre` steps,
then `concatInitPrefix` reaches `pc₂ + size` in at most `3 * T_pre + (if rm = .full then 6 else 5)`
steps, leaving `concatBank pre ⟨sw, initFr, fun _ => 0⟩` on `tHost`, `rOne = 1`,
`rLen = pre.frontier`, `rTail = 1 + pre.frontier`, all mapped callee registers `0`, and all other
ports and registers (outside `rTmp`) unchanged. -/
theorem concatInitPrefix_detReach {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r_c r_p w sw initFr pkPre T_pre pc₂ : ℕ} (tHost : ι) (rm : ResizeMode)
    (ht : .readWrite rm ≤ σ tHost) (φ : exactAdditive.Simulates B) (regs : ConcatRegs r_c r_p)
    {buildPre : Code (fun _ : Unit => .readWrite rm) B r_c} (rOut : Fin r_c)
    {pre : AddressSpace} {p₂ : Program σ B r_p} {x : Data ι r_p}
    (hp₂ : Contains p₂ pc₂ ((concatInitPrefix tHost rm ht φ regs buildPre rOut).assemble pc₂))
    (hrTail : x.regs regs.rTail = 0)
    (hhost : x.addressSpaces tHost =
      ⟨sw, if rm = .full then initFr else 1 + pre.frontier + initFr, fun _ => 0⟩)
    (hfitSw : Fits sw pre.frontier) (hfitW : Fits w (1 + pkPre))
    (hbuild : CodeExecPeak w buildPre
      ⟨x.regs ∘ regs.regMap,
        fun _ => ⟨sw, if rm = .full then initFr else pre.frontier + initFr, fun _ => 0⟩⟩
      (fun y pk =>
        y.addressSpaces () =
          prependBank (fun j : Fin pre.frontier => pre.mem j.val) ⟨sw, initFr, fun _ => 0⟩ ∧
        y.regs = Function.update (fun _ => 0) rOut pre.frontier ∧
        pk () ≤ pkPre) T_pre) :
    ∃ z k, k ≤ 3 * T_pre + (if rm = .full then 6 else 5) ∧
      DetReach w p₂ (fun t => if t = tHost then 1 + pkPre else (x.addressSpaces t).frontier)
        ⟨pc₂, x⟩ ⟨pc₂ + (concatInitPrefix tHost rm ht φ regs buildPre rOut).size, z⟩ k ∧
      z.addressSpaces tHost = concatBank pre ⟨sw, initFr, fun _ => 0⟩ ∧
      (∀ t, t ≠ tHost → z.addressSpaces t = x.addressSpaces t) ∧
      z.regs regs.rOne = 1 ∧ z.regs regs.rLen = pre.frontier ∧
      z.regs regs.rTail = 1 + pre.frontier ∧
      (∀ c, z.regs (regs.regMap c) = 0) ∧
      ∀ r, r ∉ Set.range regs.regMap → r ≠ regs.rOne → r ≠ regs.rLen →
        r ≠ regs.rTail → r ≠ regs.rTmp → z.regs r = x.regs r := by
  obtain ⟨h1L, h1T, h1m, hLT, _, hTm⟩ := regs.ne_all
  obtain ⟨ho1, hoL, hoT, _⟩ := regs.regMap_ne_all rOut
  let startFr := if rm = .full then initFr else pre.frontier + initFr
  let pkAll : ι → ℕ := fun t => if t = tHost then 1 + pkPre else (x.addressSpaces t).frontier
  have hstartLe : (if rm = .full then initFr else pre.frontier + initFr) ≤ pkPre := by
    obtain ⟨_, _, ⟨_, _, _, _, hpk⟩, hle⟩ := hbuild.program_halts.le_peak.exists_post
    exact (hle ()).1.trans hpk
  obtain ⟨x₁, pk₁, k₁, hk₁, _, ⟨hx₁h, hx₁o, hx₁1, hx₁k, hpk₁⟩, hdr₁⟩ :=
    DetReach.of_codeExecPeak (concatInit_reserve_exec (σ := σ) (B := B) (w := w) tHost rm ht regs
      hhost (by fits)) hp₂.append_left
  let tailAd : ∀ _ : Unit, AddressSpaceAdapter σ (.readWrite rm) B r_p :=
    fun _ => AddressSpaceAdapter.tailSlice tHost (.readWrite rm) ht φ
      regs.rOne regs.rTmp h1m
  have hvalid : AdaptersValid tailAd regs.regMap x₁.regs :=
    ⟨regs.regMap_inj, fun _ c => (regs.regMap_ne_all c).2.2.2,
      fun _ c => (regs.regMap_ne_all c).1, fun _ _ _ hr => hr ▸ h1m,
      fun _ _ hne => absurd rfl hne⟩
  have hrel₁ : AdapterRel tailAd regs.regMap x₁
      ⟨x.regs ∘ regs.regMap, fun _ => ⟨sw, startFr, fun _ => 0⟩⟩ x₁ :=
    AdapterRel.entry
      (fun c => hx₁k _ (regs.regMap_ne_all c).1 (regs.regMap_ne_all c).2.2.2)
      (fun () => by
        simp only [tailAd, AddressSpaceAdapter.tailSlice, hx₁h, hx₁1, startFr]
        refine AddressSpace.ext rfl ?_ (funext fun _ => by simp [slice])
        dsimp only [slice]
        omega)
      (fun () => by simp [tailAd, AddressSpaceAdapter.tailSlice, hx₁h, hx₁1])
  have htail {u₁ u₂} (hr : AdapterRel tailAd regs.regMap x₁ u₁ u₂) :
      u₂.regs regs.rOne = 1 ∧ 1 ≤ (u₂.addressSpaces tHost).frontier ∧
        (u₂.addressSpaces tHost).slice 1 ((u₂.addressSpaces tHost).frontier - 1) =
          u₁.addressSpaces () := by
    have hu1 : u₂.regs regs.rOne = 1 := (hr.frame.param_regs_eq hvalid () rfl).trans hx₁1
    exact ⟨hu1, by simpa [tailAd, AddressSpaceAdapter.tailSlice, hu1] using hr.inv (),
      by simpa [tailAd, AddressSpaceAdapter.tailSlice, hu1] using hr.views_eq ()⟩
  let pkMap : (Unit → ℕ) → (ι → ℕ) :=
    fun pk t => if t = tHost then 1 + pk () else (x.addressSpaces t).frontier
  have hpMid := contains_seq_right hp₂
  obtain ⟨y₁, y₂, pkb, k₂, hk₂, ⟨hy₁h, hy₁r, hpkb⟩, hrel₂, hdr₂⟩ :=
    (adapterMacroSound tailAd regs.regMap x₁ w 3 (by decide) (fun _ => le_rfl) hvalid pkMap
      (fun _ _ hfg t => by by_cases hte : t = tHost <;> simp [pkMap, hte, hfg ()])
      (fun hr t => by
        by_cases hte : t = tHost
        · subst t
          obtain ⟨_, hinv, hsl⟩ := htail hr
          have hvf := congrArg AddressSpace.frontier hsl
          simp only [slice, Nat.min_self] at hvf
          simp only [pkMap, ↓reduceIte]
          omega
        · simp [pkMap, hte, hr.frame.untouched_addressSpaces t (fun _ _ h => hte h.symm),
            hx₁o t hte])).compileCode_detReach
      hpMid.append_left (fun _ _ => trivial) hrel₁ hbuild
      (fun _ pk ⟨_, _, hp⟩ () => by
        simpa [tailAd, AddressSpaceAdapter.tailSlice, hx₁1] using
          (show Fits w (1 + pk ()) by fits))
  dsimp only [adapterMacroSound] at hk₂ hdr₂
  obtain ⟨hy₂1, hy₂fr, hslice⟩ := htail hrel₂
  have hy₂T : y₂.regs regs.rTail = 0 :=
    (hrel₂.frame.regs_eq _ (fun ⟨c, hc⟩ => (regs.regMap_ne_all c).2.2.1 hc)
      (fun _ => hTm)).trans ((hx₁k _ h1T.symm hTm).trans hrTail)
  have hy₂out : y₂.regs (regs.regMap rOut) = pre.frontier := by
    simp [hrel₂.regs_eq rOut, hy₁r]
  have hy₂w : (y₂.addressSpaces tHost).width = sw := by
    simpa [hx₁h] using hrel₂.frame.width_eq tHost
  have hbank := concatInit_bank_eq
    (hrel₂.frame.bounded tHost (hx₁h ▸ ⟨fun _ _ => fits_zero sw, fun _ _ => rfl⟩))
    hy₂w hy₂fr (hslice.trans hy₁h)
  have hbf : (y₂.addressSpaces tHost).frontier = 1 + pre.frontier + initFr := by
    simpa using congrArg AddressSpace.frontier hbank
  have hfitL : Fits w (1 + pre.frontier) := by
    have h := hdr₂.frontier_le_end tHost
    simp only [frontierOf, pkMap, ↓reduceIte, hbf] at h
    fits
  let z₁ := y₂.write tHost 0 pre.frontier
  let z₂ := z₁.set regs.rLen pre.frontier
  let z₃ := z₂.set regs.rTail (1 + pre.frontier)
  let z₄ := z₃.set (regs.regMap rOut) 0
  have hsum : z₂.regs regs.rOne + z₂.regs regs.rLen = 1 + pre.frontier := by
    simp [z₂, z₁, Data.set, h1L, hy₂1]
  have hstore := CodeExecPeak.store (σ := σ) (B := B) (w := w) (x := y₂) (t := tHost)
    (ht := ht.1 rfl) (a := regs.rTail) (s := regs.regMap rOut) (by omega)
    (by simpa only [hy₂w, hy₂out] using hfitSw)
  rw [hy₂T, hy₂out] at hstore
  have hcopy := CodeExecPeak.copy (σ := σ) (B := B) (w := w) (x := z₁) (d := regs.rLen)
    (s := regs.regMap rOut)
  rw [show z₁.regs (regs.regMap rOut) = pre.frontier from hy₂out] at hcopy
  have hadd : CodeExecPeak (σ := σ) (B := B) w
      (.op (exactAddOp φ regs.rTail regs.rOne regs.rLen)) z₂
      (fun z pk => z = z₃ ∧ ∀ t, pk t = (z₂.addressSpaces t).frontier) 1 :=
    .op (by rw [eval_exactAddOp (σ := σ) φ (hsum.symm ▸ hfitL), hsum]) ⟨rfl, fun _ => max_self _⟩
  have hpostExec :=
    hstore.seq_eq_same (fun t => (Data.write_frontier y₂ tHost 0 pre.frontier t).ge) <|
    hcopy.seq_eq_same (fun _ => le_rfl) <|
    hadd.seq_eq_same (fun _ => le_rfl) <|
    CodeExecPeak.const (d := regs.regMap rOut) (fits_zero w)
  obtain ⟨_, pk₃, k₃, hk₃, _, ⟨rfl, hpk₃⟩, hdr₃⟩ :=
    DetReach.of_codeExecPeak hpostExec (contains_seq_right hpMid)
  have hpk1Le : pk₁ ≤ pkAll := fun t => (hpk₁ t).trans (by
    by_cases hte : t = tHost <;> simp [pkAll, hte, hstartLe])
  have hpk2Le : pkMap pkb ≤ pkAll := fun t => by
    by_cases hte : t = tHost <;> simp [pkMap, pkAll, hte, hpkb]
  have hpk3Le : pk₃ ≤ pkAll := fun t =>
    ((hpk₃ t).trans (Data.write_frontier y₂ tHost 0 pre.frontier t)).le.trans
      ((hdr₂.frontier_le_end t).trans (hpk2Le t))
  have hdr := ((hdr₁.mono_peak hpk1Le).trans (hdr₂.mono_peak hpk2Le)).trans (hdr₃.mono_peak hpk3Le)
  refine ⟨z₄, k₁ + k₂ + k₃, by
      cases rm <;> simp only [reduceCtorEq, ↓reduceIte] at hk₁ ⊢ <;> omega, ?_,
    by simpa [z₄, z₃, z₂, z₁, Data.set, Data.write, Data.setAddressSpace] using hbank,
    fun t hne => (Data.write_addressSpaces_ne y₂ hne 0 pre.frontier).trans
      ((hrel₂.frame.untouched_addressSpaces t (fun _ _ h => hne h.symm)).trans (hx₁o t hne)),
    by simp [z₄, z₃, z₂, z₁, Data.set, ho1.symm, h1T, h1L, hy₂1],
    by simp [z₄, z₃, z₂, Data.set, hoL.symm, hLT],
    by simp [z₄, z₃, Data.set, hoT.symm],
    fun c => ?_, fun r hr h1 hL hT hm => ?_⟩
  · simpa only [concatInitPrefix, Cslib.Program.Code.size, Nat.add_assoc] using hdr
  · rcases eq_or_ne c rOut with rfl | hne
    · simp [z₄, Data.set]
    · obtain ⟨_, hcL, hcT, _⟩ := regs.regMap_ne_all c
      simp [z₄, z₃, z₂, z₁, Data.set, regs.regMap_inj.ne hne, hcT, hcL,
        hrel₂.regs_eq c, hy₁r, hne]
  · have hro : r ≠ regs.regMap rOut := fun h => hr ⟨rOut, h.symm⟩
    simp [z₄, z₃, z₂, z₁, Data.set, hro, hT, hL,
      hrel₂.frame.regs_eq r hr (fun _ => hm), hx₁k r h1 hm]

end Cslib.WordRAM.AddressSpace

end

/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Single
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.WordSize.AddressSpace.Common
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.FinCases

/-!
# Growing word-size simulation for address-space word RAMs (`w₁ ≤ w₂`)

This module compiles structured address-space programs running at uniform CPU and port width `w₁`
over `wordBasis isExact` into exact-basis programs with the same capability signature `σ` running at
uniform CPU and port width `w₂ ≥ w₁` (`0 < w₂`). Each port `t` is tightly packed starting at a
per-port anchor `baseOf t` with live target frontier `baseOf t + packedWords (src t).frontier w₁ w₂`
and `bgMem`-style preservation of cells below `baseOf t`. The target register file extends
`singleRegs r` with `k` logical-frontier slots indexed by an injection `portIdx : ι → Fin k` plus
two resize scratch lanes (matching `singleRegs r + 3` when `k = 1`).

Every flat data step (const, copy, ALU, load, and store) delegates directly to `compileOpSingle`:
stores lift through `Code.ofCode` using their `canWrite` witness, loads from possibly read-only
ports lift through `Code.ofCodeReadOnly` using `compileOpSingle_storeFree`, and register-only
operations lift port-free through `Code.ofCodeRegOnly` at `L = 0`. Growth and shrink delegate to
`WordSize.AddressSpace.growWordCode` and `shrinkWordCode`. A `compileRand` hook delegates
`Atom.rand` translation and is irrelevant to `CodeExecPeak`; `compileSingle` forwards `rand` to
`asSingleReg`-renamed `Atom.rand`.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.asSingleRegs`, `asSingleEmbed`, `asSingleReg`,
  `asSingleBaseReg`, `asSingleWidthReg`, `asSingleSizeReg`, `asSingleResizeMap`,
  `asSingleStepFactor`: register layout and per-step dilation bound (`71`).
* `Cslib.WordRAM.WordSize.AddressSpace.ASSingleScratchZero`: canonical zero-scratch predicate
  preserved by every compiled atom and re-established after scratch-using atoms by a `13`-step
  port-free clearing epilogue.
* `Cslib.WordRAM.WordSize.AddressSpace.ASSingleRel`: simulation invariant relating `w₁`-bounded
  source data and `w₂`-bounded target data across all ports.
* `Cslib.WordRAM.WordSize.AddressSpace.compileSingleWithRand`, `compileSingle`: structured growing
  compiler with pluggable `rand` hook and its `rand`-forwarding specialization.

## Main results

* `Cslib.WordRAM.WordSize.AddressSpace.compileSingleWithRand_execPeak`,
  `compileSingle_execPeak`: deterministic `CodeExecPeak` simulation with exact per-run packed peaks,
  global per-port ceiling bounds, and preserved `< baseOf t` backgrounds.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι}

/-! ## Register layout, scratch clearing, and simulation relation -/

/-- Target register count for growing single-width simulation with `r` source registers and `k`
logical frontier slots plus `2` resize scratch lanes. -/
abbrev asSingleRegs (r k : ℕ) : ℕ := singleRegs r + (k + 2)

/-- Embed the `singleRegs r` window of `Compile.Single` into `asSingleRegs r k`. -/
abbrev asSingleEmbed (r k : ℕ) (i : Fin (singleRegs r)) : Fin (asSingleRegs r k) :=
  Fin.castAdd (k + 2) i

/-- Physical register holding logical source register `i`. -/
abbrev asSingleReg (r k : ℕ) (i : Fin r) : Fin (asSingleRegs r k) :=
  asSingleEmbed r k (singleReg r i)

/-- Per-operation base-anchor scratch register inherited from `singleBaseReg`. -/
abbrev asSingleBaseReg (r k : ℕ) : Fin (asSingleRegs r k) :=
  asSingleEmbed r k (singleBaseReg r)

/-- Physical register holding logical source width `w₁`. -/
abbrev asSingleWidthReg (r k : ℕ) : Fin (asSingleRegs r k) :=
  asSingleEmbed r k (singleWidthReg r)

/-- Physical register holding the logical frontier of the `j`-th port slot. -/
abbrev asSingleSizeReg (r k : ℕ) (j : Fin k) : Fin (asSingleRegs r k) :=
  ⟨singleRegs r + j.val, Nat.add_lt_add_left (Nat.lt_add_right 2 j.isLt) _⟩

/-- Injective embedding of the twelve resize scratch lanes (the `10` single-scratch lanes plus the
two trailing lanes) into `asSingleRegs r k`. -/
abbrev asSingleResizeMap (r k : ℕ) (i : Fin 12) : Fin (asSingleRegs r k) :=
  if hi : i.val < 10 then asSingleEmbed r k (singleScratch r ⟨i.val, hi⟩)
  else if i.val = 10 then ⟨singleRegs r + k, Nat.add_lt_add_left (by omega) _⟩
  else ⟨singleRegs r + k + 1, by
    have : k + 1 < k + 2 := Nat.lt_succ_self _
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left this _⟩

/-- Per-source-step dilation factor of the address-space growing compiler. -/
abbrev asSingleStepFactor : ℕ := 71

private theorem asSingleResizeMap_inj (r k : ℕ) : Function.Injective (asSingleResizeMap r k) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold asSingleResizeMap at hv
  split_ifs at hv <;>
    simp only [asSingleEmbed, Fin.val_castAdd, singleScratch, singleRegs] at hv <;>
    exact Fin.ext (by omega)

private def IsKept (r k : ℕ) (j : Fin (asSingleRegs r k)) : Prop :=
  j.val < r ∨ j.val = r + 1 ∨ (r + 12 ≤ j.val ∧ j.val < r + 12 + k)

private theorem isKept_reg (r k : ℕ) (i : Fin r) : IsKept r k (asSingleReg r k i) :=
  .inl i.isLt

private theorem isKept_width (r k : ℕ) : IsKept r k (asSingleWidthReg r k) :=
  .inr (.inl rfl)

private theorem isKept_size (r k : ℕ) (q : Fin k) : IsKept r k (asSingleSizeReg r k q) :=
  .inr (.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left q.isLt _⟩)

private theorem not_isKept_base (r k : ℕ) : ¬IsKept r k (asSingleBaseReg r k) := by
  unfold IsKept
  simp only [asSingleBaseReg, asSingleEmbed, Fin.val_castAdd, singleBaseReg]
  omega

private theorem not_isKept_resize (r k : ℕ) (m : Fin 12) :
    ¬IsKept r k (asSingleResizeMap r k m) := by
  unfold IsKept asSingleResizeMap
  split_ifs <;> simp only [asSingleEmbed, Fin.val_castAdd, singleScratch, singleRegs] <;> omega

private def asSingleScratchList (r k : ℕ) : List (Fin (asSingleRegs r k)) :=
  asSingleBaseReg r k :: List.ofFn (asSingleResizeMap r k)

/-- `asSingleBaseReg` and all twelve `asSingleResizeMap` lanes are zero in `tgt`. -/
@[expose] def ASSingleScratchZero (r k : ℕ) (tgt : AddressSpace.Data ι (asSingleRegs r k)) :
    Prop :=
  tgt.regs (asSingleBaseReg r k) = 0 ∧ ∀ m : Fin 12, tgt.regs (asSingleResizeMap r k m) = 0

private def clearASSingleScratch (r k : ℕ) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  clearListCode (asSingleScratchList r k)

/-- Simulation invariant linking `w₁`-bounded, uniformly `w₁`-wide source data `src` and
`w₂`-bounded, uniformly `w₂`-wide target data `tgt` with logical registers mirrored, `w₁` in the
width register, per-port logical frontiers in `sizeReg ∘ portIdx`, and per-port packed memory
anchored at `baseOf`. -/
structure ASSingleRel {ι : Type*} (r k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ)
    (src : AddressSpace.Data ι r) (tgt : AddressSpace.Data ι (asSingleRegs r k)) : Prop where
  /-- Source data is bounded at CPU width `w₁`. -/
  src_bounded : src.Bounded w₁
  /-- Target data is bounded at CPU width `w₂`. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Every source port has cell width `w₁`. -/
  src_width : ∀ t, (src.addressSpaces t).width = w₁
  /-- Every target port has cell width `w₂`. -/
  tgt_width : ∀ t, (tgt.addressSpaces t).width = w₂
  /-- The width register holds `w₁`. -/
  width_eq : tgt.regs (asSingleWidthReg r k) = w₁
  /-- Each logical register mirrors its source word verbatim. -/
  reg_eq : ∀ i : Fin r, tgt.regs (asSingleReg r k i) = src.regs i
  /-- Each target port's frontier is `baseOf t + packedWords (src t).frontier w₁ w₂`. -/
  frontier_eq : ∀ t, (tgt.addressSpaces t).frontier =
    baseOf t + packedWords (src.addressSpaces t).frontier w₁ w₂
  /-- Each port's `sizeReg` stores its source logical frontier. -/
  size_eq : ∀ t, tgt.regs (asSingleSizeReg r k (portIdx t)) = (src.addressSpaces t).frontier
  /-- Each target port tightly packs the corresponding source port above `baseOf t`. -/
  packed : ∀ t, PackedMem (baseOf t) (src.addressSpaces t).frontier w₁ w₂
    (src.addressSpaces t).mem (tgt.addressSpaces t).mem

private theorem size_ne_embed {r k : ℕ} (q : Fin k) (i : Fin (singleRegs r)) :
    asSingleSizeReg r k q ≠ asSingleEmbed r k i := fun h => by
  have hv := congrArg Fin.val h
  have hi := i.isLt
  simp only [asSingleEmbed, Fin.val_castAdd] at hv
  omega

private def singleLayout (r k : ℕ) : ASLayout (singleRegs r) (asSingleRegs r k) k where
  embed := asSingleEmbed r k
  baseSlot := singleBaseReg r
  widthSlot := singleWidthReg r
  sizeReg := asSingleSizeReg r k
  rmap := asSingleResizeMap r k
  kept := IsKept r k
  embed_inj := Fin.castAdd_injective _ _
  size_inj _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  rmap_inj := asSingleResizeMap_inj r k
  width_kept := isKept_width r k
  size_kept := isKept_size r k
  base_not_kept := not_isKept_base r k
  rmap_not_kept := not_isKept_resize r k
  size_ne_embed := size_ne_embed

private def singleRegRel (r : ℕ) (sr : Fin r → ℕ) (tr : Fin (singleRegs r) → ℕ) : Prop :=
  ∀ i : Fin r, tr (singleReg r i) = sr i

private theorem singleRegRel_congr {r k : ℕ} {sr : Fin r → ℕ} {tr₁ tr₂ : Fin (singleRegs r) → ℕ}
    (h : ∀ i, (singleLayout r k).kept ((singleLayout r k).embed i) → tr₁ i = tr₂ i)
    (hr : singleRegRel r sr tr₁) : singleRegRel r sr tr₂ :=
  fun i => (h (singleReg r i) (isKept_reg r k i)).symm.trans (hr i)

private theorem singleRel_iff {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)} :
    ASSingleRel r k w₁ w₂ portIdx baseOf src tgt ↔
      ASPortRel (singleLayout r k) (singleRegRel r) w₁ w₂ portIdx baseOf src tgt :=
  ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩,
   fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

private theorem asSingleRel_set_reg {r k w₁ w₂ v : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {x : AddressSpace.Data ι (asSingleRegs r k)}
    (hle : w₁ ≤ w₂) (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src x)
    (d : Fin r) (hv : Fits w₁ v) :
    ASSingleRel r k w₁ w₂ portIdx baseOf (src.set d v) (x.set (asSingleReg r k d) v) where
  src_bounded := hrel.src_bounded.set hv
  tgt_bounded := hrel.tgt_bounded.set (hv.mono hle)
  src_width := hrel.src_width
  tgt_width := hrel.tgt_width
  width_eq := (Function.update_of_ne (fun h => by
    have := congrArg Fin.val h
    simp only [asSingleWidthReg, asSingleReg, asSingleEmbed, Fin.val_castAdd,
      singleWidthReg, singleReg] at this
    omega) _ _).trans hrel.width_eq
  reg_eq i := by
    have heq : asSingleReg r k i = asSingleReg r k d ↔ i = d :=
      ⟨fun h => Fin.ext (by simpa [asSingleReg, asSingleEmbed, singleReg] using congrArg Fin.val h),
        congrArg _⟩
    simp only [AddressSpace.Data.set, Function.update_apply, heq, hrel.reg_eq]
  frontier_eq := hrel.frontier_eq
  size_eq t := (Function.update_of_ne (size_ne_embed _ _) _ _).trans (hrel.size_eq t)
  packed := hrel.packed

/-! ## Compiler definition -/

/-- Compile structured address-space code over `wordBasis isExact` to exact-basis target code at
wider width `w₂ ≥ w₁`, threading `Atom.rand` through `compileRand`. -/
def compileSingleWithRand (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) :
    AddressSpace.Code σ (wordBasis isExact) r → AddressSpace.Code σ .exact (asSingleRegs r k)
  | Cslib.Program.Code.skip => .skip
  | Cslib.Program.Code.op (.op o) =>
    compilePortOp (singleLayout r k) (compileOpSingle isExact) (clearASSingleScratch r k)
      (fun d s => .op (.copy (asSingleReg r k d) s))
      (fun d s => .op (.copy (asSingleReg r k d) s)) portIdx baseOf o
  | Cslib.Program.Code.op (.rand d s) => compileRand d s
  | Cslib.Program.Code.seq c₁ c₂ =>
    .seq (compileSingleWithRand isExact portIdx baseOf compileRand c₁)
      (compileSingleWithRand isExact portIdx baseOf compileRand c₂)
  | Cslib.Program.Code.branch cd p q =>
    .branch (cd.rename (asSingleReg r k))
      (compileSingleWithRand isExact portIdx baseOf compileRand p)
      (compileSingleWithRand isExact portIdx baseOf compileRand q)
  | Cslib.Program.Code.loop cd body =>
    .loop (cd.rename (asSingleReg r k))
      (compileSingleWithRand isExact portIdx baseOf compileRand body)
  | Cslib.Program.Code.loopUntil cd body =>
    .loopUntil (cd.rename (asSingleReg r k))
      (compileSingleWithRand isExact portIdx baseOf compileRand body)

/-- Wrapper instantiating `compileSingleWithRand` by forwarding `Atom.rand` through `asSingleReg`,
matching single-word randomized simulation when `w₁ ≤ w₂` (faulting under `CodeExecPeak`). -/
@[expose] def compileSingle (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (c : AddressSpace.Code σ (wordBasis isExact) r) :
    AddressSpace.Code σ .exact (asSingleRegs r k) :=
  compileSingleWithRand isExact portIdx baseOf
    (fun d s => .rand (asSingleReg r k d) (asSingleReg r k s)) c

/-- Equation lemma for `compileSingleWithRand` on `Code.skip`. -/
@[simp] theorem compileSingleWithRand_skip (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) :
    compileSingleWithRand isExact portIdx baseOf f .skip = .skip := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.rand`. -/
@[simp] theorem compileSingleWithRand_rand (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k)) (d s : Fin r) :
    compileSingleWithRand isExact portIdx baseOf f (.rand d s) = f d s := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.seq`. -/
@[simp] theorem compileSingleWithRand_seq (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (c₁ c₂ : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.seq c₁ c₂) =
      .seq (compileSingleWithRand isExact portIdx baseOf f c₁)
        (compileSingleWithRand isExact portIdx baseOf f c₂) := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.branch`. -/
@[simp] theorem compileSingleWithRand_branch (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (cd : Cond r) (p q : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.branch cd p q) =
      .branch (cd.rename (asSingleReg r k))
        (compileSingleWithRand isExact portIdx baseOf f p)
        (compileSingleWithRand isExact portIdx baseOf f q) := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.loop`. -/
@[simp] theorem compileSingleWithRand_loop (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.loop cd body) =
      .loop (cd.rename (asSingleReg r k))
        (compileSingleWithRand isExact portIdx baseOf f body) := by
  rw [compileSingleWithRand]

/-- Equation lemma for `compileSingleWithRand` on `Code.loopUntil`. -/
@[simp] theorem compileSingleWithRand_loopUntil (isExact : Bool) {r k : ℕ} (portIdx : ι → Fin k)
    (baseOf : ι → ℕ)
    (f : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (cd : Cond r) (body : AddressSpace.Code σ (wordBasis isExact) r) :
    compileSingleWithRand isExact portIdx baseOf f (.loopUntil cd body) =
      .loopUntil (cd.rename (asSingleReg r k))
        (compileSingleWithRand isExact portIdx baseOf f body) := by
  rw [compileSingleWithRand]

/-! ## Simulation helpers and per-atom correctness -/

private theorem asSingleCond_holds {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k} {baseOf : ι → ℕ}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt) (cd : Cond r) :
    (cd.rename (asSingleReg r k)).Holds ⟨tgt.regs, fun _ => 0⟩ ↔
      cd.Holds ⟨src.regs, fun _ => 0⟩ := by
  cases cd <;> simp only [Cond.rename, Cond.Holds, hrel.reg_eq]

private abbrev SSimPost {ι : Type*} (r k w₁ w₂ : ℕ) (portIdx : ι → Fin k) (baseOf : ι → ℕ) :=
  SimPost w₁ w₂ portIdx baseOf (asSingleSizeReg r k) (ASSingleRel r k w₁ w₂ portIdx baseOf)
    (ASSingleScratchZero r k)

private theorem clearASSingleScratch_exec [DecidableEq ι] {r k w₁ w₂ : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {src : AddressSpace.Data ι r} {x : AddressSpace.Data ι (asSingleRegs r k)}
    (hrel : ASPortRel (singleLayout r k) (singleRegRel r) w₁ w₂ portIdx baseOf src x) :
    ∃ y : AddressSpace.Data ι (asSingleRegs r k),
      CodeExecPeak (σ := σ) w₂ (clearASSingleScratch r k) x
        (fun u pk => u = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 13 ∧
      ASSingleRel r k w₁ w₂ portIdx baseOf src y ∧ y.addressSpaces = x.addressSpaces ∧
      ASSingleScratchZero r k y ∧
      ∀ q : Fin k, y.regs (asSingleSizeReg r k q) = x.regs (asSingleSizeReg r k q) := by
  obtain ⟨y, hy, hyb, has, hy0, hyf⟩ :=
    clearList_exec (σ := σ) (asSingleScratchList r k) hrel.tgt_bounded
  have hkept (j : Fin (asSingleRegs r k)) (hj : IsKept r k j) : y.regs j = x.regs j :=
    hyf j fun hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact not_isKept_base r k hj
      · obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hmem'
        exact not_isKept_resize r k m hj
  exact ⟨y, by simpa [clearASSingleScratch, asSingleScratchList] using hy,
    singleRel_iff.mpr (hrel.of_kept singleRegRel_congr hyb has hkept), has,
    ⟨hy0 _ (List.mem_cons_self ..), fun m => hy0 _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨m, rfl⟩))⟩,
    fun q => hkept _ (isKept_size r k q)⟩

private theorem singleFlatOpSim {isExact : Bool} {r w₁ w₂ : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (o : WordRAM.Op (wordBasis isExact) r) :
    FlatOpSim w₁ w₂ singleStepFactor (singleBaseReg r) (singleWidthReg r) (singleRegRel r) o
      (compileOpSingle isExact o) := by
  intro _ _ _ _ _ hfit hxb hsr hbase hwidth hreg hpack hb he
  obtain ⟨yd, hyd, hryd, hym⟩ :=
    compileOpSingle_execBounded hw₂ hle hfit ⟨hxb, hsr, hbase, hwidth, hreg, hpack⟩ hb he
  exact ⟨yd, hyd, hryd.width_eq, hryd.reg_eq, hryd.packed, hym⟩

private theorem copyKept_exec [DecidableEq ι] {r k w₁ w₂ v : ℕ} {portIdx : ι → Fin k}
    {baseOf : ι → ℕ} {d : Fin r} {s : Fin (asSingleRegs r k)}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hle : w₁ ≤ w₂) (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (hs : tgt.regs s = v) (hv : Fits w₁ v)
    (hp : post (src.set d v) (fun p => (src.addressSpaces p).frontier)) :
    CodeExecPeak (σ := σ) (B := .exact) w₂ (.op (.copy (asSingleReg r k d) s)) tgt
      (SSimPost r k w₁ w₂ portIdx baseOf tgt post) asSingleStepFactor :=
  (hs ▸ CodeExecPeak.copy (σ := σ) (B := .exact) (w := w₂) (x := tgt)
    (d := asSingleReg r k d) (s := s)).mono (fun _ pk ⟨hz, hpk⟩ => hz ▸
    ⟨⟨src.set d v, _, hp, asSingleRel_set_reg hle hrel d hv,
      fun p => (hpk p).trans (hrel.frontier_eq p)⟩,
      fun ⟨hb, hm⟩ => ⟨(Function.update_of_ne (fun h : asSingleBaseReg r k = asSingleReg r k d =>
          not_isKept_base r k (h.symm ▸ isKept_reg r k d)) _ _).trans hb,
        fun m => (Function.update_of_ne (fun h : asSingleResizeMap r k m = asSingleReg r k d =>
          not_isKept_resize r k m (h.symm ▸ isKept_reg r k d)) _ _).trans (hm m)⟩,
      fun j _ => Function.update_of_ne (size_ne_embed j _) _ _,
      fun _ _ _ => rfl⟩) (by decide)

/-- Deterministic `CodeExecPeak` simulation of `compileSingleWithRand` for `w₁ ≤ w₂` and `0 < w₂`
(valid for any `compileRand`, as `CodeExecPeak` executes no `rand` atoms). Each target per-port
peak equals `baseOf p + packedWords (pk₁ p) w₁ w₂` for some reachable source peak `pk₁` and is
bounded by the global ceiling `baseOf p + packedWords (S_peak p) w₁ w₂`; background cells below
`baseOf p`, scratch zeroing, and unused `sizeReg` slots are preserved. -/
theorem compileSingleWithRand_execPeak {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ T : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx)
    (baseOf : ι → ℕ)
    (compileRand : Fin r → Fin r → AddressSpace.Code σ .exact (asSingleRegs r k))
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    {c : AddressSpace.Code σ (wordBasis isExact) r}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (h : CodeExecPeak w₁ c src post T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    CodeExecPeak w₂ (compileSingleWithRand isExact portIdx baseOf compileRand c) tgt
      (fun z pk₂ =>
        (∃ y pk₁, post y pk₁ ∧ ASSingleRel r k w₁ w₂ portIdx baseOf y z ∧
          ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
        (∀ p, pk₂ p ≤ baseOf p + packedWords (S_peak p) w₁ w₂) ∧
        (ASSingleScratchZero r k tgt → ASSingleScratchZero r k z) ∧
        (∀ j : Fin k, j ∉ Set.range portIdx →
          z.regs (asSingleSizeReg r k j) = tgt.regs (asSingleSizeReg r k j)) ∧
        ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a)
      (asSingleStepFactor * T) := by
  suffices hsuff : CodeExecPeak w₂
      (compileSingleWithRand isExact portIdx baseOf compileRand c) tgt
      (SSimPost r k w₁ w₂ portIdx baseOf tgt post) (asSingleStepFactor * T) from
    hsuff.mono (fun _ _ ⟨⟨y, pk₁, hp, hr, hpk⟩, rest⟩ => ⟨⟨y, pk₁, hp, hr, hpk⟩,
      fun p => (hpk p).le.trans (Nat.add_le_add_left
        (packedWords_mono (hpeak y pk₁ hp hr.src_bounded p) le_rfl) _), rest⟩) le_rfl
  dsimp only [asSingleStepFactor]
  induction h generalizing tgt with
  | skip hp => exact compileSingleWithRand_skip .. ▸ .skip (sim_refl hrel hrel.frontier_eq hp)
  | op he hp =>
    rw [compileSingleWithRand, Nat.mul_one]
    exact compilePortOp_exec (C := 1) hpInj hw₂ (by omega) (@singleRegRel_congr r k)
      (fun fo _ => singleFlatOpSim hw₂ hle fo) (fun _ _ => compileOpSingle_storeFree trivial)
      clearASSingleScratch_exec le_rfl (by decide) (fun _ _ _ => copyKept_exec hle hrel)
      (fun d t _ _ hfitE hfitS hpush hp' => by
        have hcpy := hrel.size_eq t ▸ CodeExecPeak.copy (σ := σ) (B := .exact) (w := w₂)
          (x := tgt) (d := asSingleReg r k d) (s := asSingleSizeReg r k (portIdx t))
        exact (withClear_exec
          (growPort_exec (C := 1) hpInj (by omega) (@singleRegRel_congr r k) hcpy
            (singleRel_iff.mp (asSingleRel_set_reg hle hrel d (by fits))) rfl
            (fun q => Function.update_of_ne (size_ne_embed q _) _ _)
            hfitE (hfitS.mono hle) hpush hp')
          clearASSingleScratch_exec).mono_bound (by decide))
      hfitEnd (singleRel_iff.mp hrel)
      (hpeak _ _ hp (AddressSpace.Op.eval_bounded hrel.src_bounded he)) he hp
  | seq _ h₂ ih₁ ih₂ =>
    rw [compileSingleWithRand_seq, Nat.mul_add]
    exact (ih₁ hrel (peak_le_left_of_seq h₂ hpeak)).seq
      (sim_join hpeak fun y pk hy hk _ hr => ih₂ y pk hy hr hk)
  | branch_pos hc _ ih =>
    rw [compileSingleWithRand_branch]
    exact ((ih hrel hpeak).branch_pos ((asSingleCond_holds hrel _).mpr hc)).mono_bound (by omega)
  | branch_neg hc _ ih =>
    rw [compileSingleWithRand_branch]
    exact ((ih hrel hpeak).branch_neg (mt (asSingleCond_holds hrel _).mp hc)).mono_bound (by omega)
  | loop_exit hc hp =>
    rw [compileSingleWithRand_loop]
    exact (CodeExecPeak.loop_exit (mt (asSingleCond_holds hrel _).mp hc)
      (sim_refl hrel hrel.frontier_eq hp)).mono_bound (by decide)
  | loop_iter hc _ hl ihb ihl =>
    rw [compileSingleWithRand_loop]
    exact ((ihb hrel (peak_le_left_of_seq hl hpeak)).loop_iter ((asSingleCond_holds hrel _).mpr hc)
      (sim_join hpeak fun y pk hy hk _ hr =>
        compileSingleWithRand_loop .. ▸ ihl y pk hy hr hk)).mono_bound (by omega)
  | loopUntil_exit hc hp =>
    rw [compileSingleWithRand_loopUntil]
    exact (CodeExecPeak.loopUntil_exit ((asSingleCond_holds hrel _).mpr hc)
      (sim_refl hrel hrel.frontier_eq hp)).mono_bound (by decide)
  | loopUntil_iter hc _ hl ihb ihl =>
    rw [compileSingleWithRand_loopUntil]
    exact ((ihb hrel (peak_le_left_of_seq hl hpeak)).loopUntil_iter
      (mt (asSingleCond_holds hrel _).mp hc)
      (sim_join hpeak fun y pk hy hk _ hr =>
        compileSingleWithRand_loopUntil .. ▸ ihl y pk hy hr hk)).mono_bound (by omega)
  | mono _ hpost hb ih =>
    exact (ih hrel fun y pk hp => hpeak y pk (hpost y pk hp)).mono
      (fun _ _ ⟨⟨y, pk₁, hp, hr, hpk⟩, rest⟩ => ⟨⟨y, pk₁, hpost y pk₁ hp, hr, hpk⟩, rest⟩)
      (Nat.mul_le_mul_left _ hb)

/-- Deterministic `CodeExecPeak` simulation of `compileSingle` for `w₁ ≤ w₂` and `0 < w₂`. -/
theorem compileSingle_execPeak {isExact : Bool} [DecidableEq ι] {r k w₁ w₂ T : ℕ}
    {portIdx : ι → Fin k} (hpInj : Function.Injective portIdx)
    (baseOf : ι → ℕ)
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) {S_peak : ι → ℕ}
    (hfitEnd : ∀ p, Fits w₂ (baseOf p + packedWords (S_peak p) w₁ w₂))
    {c : AddressSpace.Code σ (wordBasis isExact) r}
    {src : AddressSpace.Data ι r} {tgt : AddressSpace.Data ι (asSingleRegs r k)}
    {post : AddressSpace.Data ι r → (ι → ℕ) → Prop}
    (hrel : ASSingleRel r k w₁ w₂ portIdx baseOf src tgt)
    (h : CodeExecPeak w₁ c src post T)
    (hpeak : ∀ y pk, post y pk → y.Bounded w₁ → ∀ p, pk p ≤ S_peak p) :
    CodeExecPeak w₂ (compileSingle isExact portIdx baseOf c) tgt
      (fun z pk₂ =>
        (∃ y pk₁, post y pk₁ ∧ ASSingleRel r k w₁ w₂ portIdx baseOf y z ∧
          ∀ p, pk₂ p = baseOf p + packedWords (pk₁ p) w₁ w₂) ∧
        (∀ p, pk₂ p ≤ baseOf p + packedWords (S_peak p) w₁ w₂) ∧
        (ASSingleScratchZero r k tgt → ASSingleScratchZero r k z) ∧
        (∀ j : Fin k, j ∉ Set.range portIdx →
          z.regs (asSingleSizeReg r k j) = tgt.regs (asSingleSizeReg r k j)) ∧
        ∀ p a, a < baseOf p → (z.addressSpaces p).mem a = (tgt.addressSpaces p).mem a)
      (asSingleStepFactor * T) :=
  compileSingleWithRand_execPeak hpInj baseOf _ hw₂ hle hfitEnd hrel h hpeak

/-! ## Boundary and non-vacuity witness -/

section Examples

private def exSig : AddressSpaceSig Bool
  | false => .readOnly
  | true => .readWrite .full

private def exPortIdx : Bool → Fin 2
  | false => 0
  | true => 1

private def exBaseOf : Bool → ℕ
  | false => 0
  | true => 1

private def exSrc : AddressSpace.Data Bool 3 :=
  AddressSpace.Data.init fun
    | false => AddressSpace.ofList 3 [5, 6]
    | true => AddressSpace.ofList 3 []

private def exTgt : AddressSpace.Data Bool (asSingleRegs 3 2) :=
  ((AddressSpace.Data.init fun
    | false => AddressSpace.ofList 4 [5, 3]
    | true => AddressSpace.ofList 4 [15]).set
    (asSingleWidthReg 3 2) 3).set (asSingleSizeReg 3 2 0) 2

private theorem exSrc_bounded : exSrc.Bounded 3 := by
  refine AddressSpace.Data.bounded_init 3 ?_
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exTgt_bounded : exTgt.Bounded 4 := by
  refine ((AddressSpace.Data.bounded_init 4 ?_).set (by decide)).set (by decide)
  rintro (_ | _) <;> exact AddressSpace.bounded_ofList_iff.mpr (by decide)

private theorem exRel : ASSingleRel 3 2 3 4 exPortIdx exBaseOf exSrc exTgt where
  src_bounded := exSrc_bounded
  tgt_bounded := exTgt_bounded
  src_width := by rintro (_ | _) <;> rfl
  tgt_width := by rintro (_ | _) <;> rfl
  width_eq := by decide
  reg_eq := by decide
  frontier_eq := by rintro (_ | _) <;> decide
  size_eq := by rintro (_ | _) <;> decide
  packed := by
    rintro (_ | _)
    · refine ⟨fun i hi => ?_, fun a _ ha => by
          change a < 2 at ha
          interval_cases a <;> decide,
        fun bit hlo hhi => by
          change 6 ≤ bit at hlo
          change bit < 8 at hhi
          interval_cases bit <;> decide⟩
      rw [readWord_eq_readPacked (by decide)]
      change i < 2 at hi
      interval_cases i <;> decide
    · exact packedMem_zero (base := 1) (S := 0) (w₁ := 3) (w₂ := 4) (by decide)
        fun _ hlo hhi => by
          simp only [packedWords_zero, Nat.add_zero] at hhi
          omega

private def exCode : AddressSpace.Code exSig (wordBasis true) 3 :=
  .seq (.op (.const 1 1)) <|
  .seq (.op (.load 0 false 1)) <|
  .seq (.op (.grow 1 true rfl)) <|
  .seq (.op (.store true rfl 1 0)) <|
  .seq (.op (.addressSpaceLen 1 true)) <|
  .seq (.op (.addressSpaceWidth 2 false)) <|
  .op (.shrink true rfl)

private def exPost (y : AddressSpace.Data Bool 3) (pk : Bool → ℕ) : Prop :=
  y.regs 0 = 6 ∧ y.regs 1 = 1 ∧ y.regs 2 = 3 ∧ (y.addressSpaces true).frontier = 0 ∧
    pk false ≤ 2 ∧ pk true ≤ 1

private theorem exCode_exec : CodeExecPeak 3 exCode exSrc exPost 7 := by
  unfold exCode
  refine CodeExecPeak.mono_bound (b₁ := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) ?_ le_rfl
  refine CodeExecPeak.seq_eq_same (CodeExecPeak.const (by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same (y := (exSrc.set 1 1).set 0 6)
    (.op (y := (exSrc.set 1 1).set 0 6) rfl ⟨rfl, fun _ => max_self _⟩) (fun _ => le_rfl) ?_
  refine CodeExecPeak.grow_seq (by decide) ?_
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.store (show 0 < 1 by decide) (show Fits 3 6 by decide))
    (fun p => by cases p <;> exact le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (CodeExecPeak.addressSpaceLen (show Fits 3 1 by decide)) (fun _ => le_rfl) ?_
  refine CodeExecPeak.seq_eq_same
    (.op (AddressSpace.Data.put_eq_some.mpr ⟨show Fits 3 3 by decide, rfl⟩)
      ⟨rfl, fun _ => max_self _⟩)
    (fun _ => le_rfl) ?_
  exact (CodeExecPeak.shrink (show 1 ≤ 1 by decide)).mono (fun _ pk ⟨hz, hpk⟩ => hz ▸
    ⟨rfl, rfl, rfl, rfl, (hpk false).le, (hpk true).le⟩) le_rfl

-- Non-vacuity: `k = 2` with a read-only input, a cross-boundary load of `6` (`w₁ = 3 < w₂ = 4`),
-- `grow`/`store`/`addressSpaceLen`/`addressSpaceWidth`/`shrink` on a `.full` state port with a
-- preserved header word at `0 < baseOf true = 1`, and canonical scratch zeroing.
private example : CodeExecPeak 4 (compileSingle true exPortIdx exBaseOf exCode) exTgt
    (fun z pk => z.Bounded 4 ∧ z.regs (asSingleReg 3 2 0) = 6 ∧ z.regs (asSingleReg 3 2 1) = 1 ∧
      z.regs (asSingleReg 3 2 2) = 3 ∧
      (z.addressSpaces true).frontier = 1 ∧ (z.addressSpaces true).mem 0 = 15 ∧
      ASSingleScratchZero 3 2 z ∧ pk false ≤ 2 ∧ pk true ≤ 2) 497 := by
  have hinj : Function.Injective exPortIdx := by decide
  have hfit : ∀ p : Bool, Fits 4 (exBaseOf p + packedWords (cond p 1 2) 3 4) := by decide
  have hsz : ASSingleScratchZero 3 2 exTgt := ⟨by decide, fun m => by fin_cases m <;> decide⟩
  refine (compileSingle_execPeak (S_peak := fun p => cond p 1 2) hinj exBaseOf
    (by decide) (by decide) hfit exRel exCode_exec
    (fun _ _ hp _ p => match p with
      | false => hp.2.2.2.2.1
      | true => hp.2.2.2.2.2)).mono ?_ le_rfl
  rintro z pk ⟨⟨y, _, ⟨hy0, hy1, hy2, hyf, _, _⟩, hrz, _⟩, hpk, hclr, _, hbg⟩
  refine ⟨hrz.tgt_bounded, (hrz.reg_eq 0).trans hy0, (hrz.reg_eq 1).trans hy1,
    (hrz.reg_eq 2).trans hy2,
    (hrz.frontier_eq true).trans (by simp [exBaseOf, hyf]),
    hbg true 0 (by decide), hclr hsz, hpk false, hpk true⟩

end Examples

end Cslib.WordRAM.WordSize.AddressSpace

end

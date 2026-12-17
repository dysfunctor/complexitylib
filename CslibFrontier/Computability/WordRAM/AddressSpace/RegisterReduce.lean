/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.RegisterReduce.ExactAdditive
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.FinCases

/-!
# Generic 2-register reduction for address-space word RAMs

This module compiles structured address-space programs `Code σ B r` to `Code σ B 2` by prepending
the `r` virtual registers as cells `[0, r)` of a designated writable port `t_park : ι` and shifting
every `t_park` user address and `t_park` frontier upward by `r`. Two physical scratch registers
`r0` and `r1` suffice whenever `B` simulates `exactAdditive` (for address and length offsetting on
`t_park`) and every operation of `B` has arity at most `2`.

Since the parked prefix sits at `[0, r)` and every valid source shrink on `t_park` pops above the
prefix, shrinking compiles verbatim to `.op (.shrink t ht)` with no shrink-free restriction and no
lower-bounded execution predicate. Single-cell `grow` on `t_park` allocates at the shifted frontier
and subtracts `r` from the returned index. Ports other than `t_park` are untouched by embedding.

## Main definitions

* `Cslib.WordRAM.AddressSpace.RegisterReduce.dilation`: uniform `9`-step dilation bound.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.embWith`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.emb`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.embCond`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.embCleared`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.decode`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.shiftPeak`: `r`-to-`2` state embeddings, left inverse,
  and peak-frontier shift.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.compileOp`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileAtom`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCode`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileWithClear`: structured `r`-to-`2` compiler and
  prefix-clearing wrapper.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.clearPrefix`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.growZeroPrefix`: unrolled `2`-register prefix clear and
  zero-initialized prefix grow (substrate for `.full` growable-port initialization starting from a
  zero-filled parking bank of any initial frontier).

## Main results

* `Cslib.WordRAM.AddressSpace.RegisterReduce.decode_emb`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.emb_injective`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.emb_bounded`: unconditional left inverse and
  injectivity plus boundedness transport when `w ≤ (x.addressSpaces t_park).width`.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCode_size_le`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.growZeroPrefix_size`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCode_not_readsWidth`: assembled-size bounds and
  width-read preservation.
* `Cslib.WordRAM.AddressSpace.RegisterReduce.compileCode_execPeak`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.compileWithClear_execPeak`,
  `Cslib.WordRAM.AddressSpace.RegisterReduce.prependGrow_execPeak`: execution simulation
  with `dilation * n` step overhead and `shiftPeak` peak propagation, plus composed exit-clear and
  entry-grow variants.
-/

public section

namespace Cslib.WordRAM.AddressSpace.RegisterReduce

open Cslib.WordRAM.RegisterReduce (exactAdditive condRegs)

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

/-! ## Layout, embedding, and projection -/

/-- First physical scratch register. -/
abbrev r0 : Fin 2 := 0

/-- Second physical scratch register. -/
abbrev r1 : Fin 2 := 1

/-- Uniform per-step and per-instruction dilation factor. -/
abbrev dilation : ℕ := 9

/-- Embed `x` with scratch values `v0`, `v1`, parking `x.regs` at the front of `t_park`. -/
@[expose] def embWith [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ) (x : Data ι r) : Data ι 2 :=
  ⟨![v0, v1], Function.update x.addressSpaces t_park (prependBank x.regs (x.addressSpaces t_park))⟩

/-- Canonical `2`-register embedding with both scratch registers cleared to `0`. -/
@[expose] def emb [DecidableEq ι] (t_park : ι) (x : Data ι r) : Data ι 2 :=
  embWith t_park 0 0 x

/-- `emb t_park x` with all parked virtual-register cells overwritten with `0`. -/
@[expose] def embCleared [DecidableEq ι] (t_park : ι) (x : Data ι r) : Data ι 2 :=
  emb t_park (Data.init (r := r) x.addressSpaces)

/-- Recover source registers and address spaces from any `2`-register state. -/
@[expose] def decode [DecidableEq ι] (t_park : ι) (z : Data ι 2) : Data ι r :=
  ⟨fun j => (z.addressSpaces t_park).mem j.val,
    Function.update z.addressSpaces t_park (dropBank r (z.addressSpaces t_park))⟩

/-- Shift a per-port peak vector by `+ r` at `t_park` and leave other ports unchanged. -/
@[expose] def shiftPeak [DecidableEq ι] (r : ℕ) (t_park : ι) (pk : ι → ℕ) (i : ι) : ℕ :=
  if i = t_park then pk i + r else pk i

/-- Physical `r0`/`r1` comparison mirroring `c`. -/
def condOp : Cond r → Cond 2
  | .eq _ _ => .eq r0 r1
  | .lt _ _ => .lt r0 r1

/-- Embedding with `c`'s operands loaded into `r0` and `r1`. -/
@[expose] def embCond [DecidableEq ι] (t_park : ι) (c : Cond r) (x : Data ι r) : Data ι 2 :=
  embWith t_park (x.regs (condRegs c).1) (x.regs (condRegs c).2) x

private theorem update_prependMem_lt (regs : Fin r → ℕ) (mem : ℕ → ℕ) (j : Fin r) (v : ℕ) :
    Function.update (prependMem regs mem) j.val v =
      prependMem (Function.update regs j v) mem := by
  funext a
  by_cases ha : a = j.val
  · subst ha
    simp [prependMem_lt]
  · rw [Function.update_of_ne ha]
    unfold prependMem
    split_ifs with h
    · rw [Function.update_of_ne (fun heq => ha (congrArg Fin.val heq))]
    · rfl

/-- Port `t_park` of `embWith` is `prependBank` applied to the source bank. -/
@[simp] theorem embWith_park [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ) (x : Data ι r) :
    (embWith t_park v0 v1 x).addressSpaces t_park =
      prependBank x.regs (x.addressSpaces t_park) := by
  simp [embWith]

/-- Ports other than `t_park` are unchanged by `embWith`. -/
theorem embWith_ne [DecidableEq ι] {t_park i : ι} (hne : i ≠ t_park) (v0 v1 : ℕ) (x : Data ι r) :
    (embWith t_park v0 v1 x).addressSpaces i = x.addressSpaces i := by
  simp [embWith, Function.update_of_ne hne]

/-- Embedded per-port frontiers are `shiftPeak` of source frontiers. -/
theorem embWith_frontier [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ) (x : Data ι r) (i : ι) :
    ((embWith t_park v0 v1 x).addressSpaces i).frontier =
      shiftPeak r t_park (fun t => (x.addressSpaces t).frontier) i := by
  by_cases hi : i = t_park <;> simp [embWith, prependBank, shiftPeak, hi]

/-- Embedding preserves every port's cell width. -/
@[simp] theorem embWith_width [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ) (x : Data ι r) (i : ι) :
    ((embWith t_park v0 v1 x).addressSpaces i).width = (x.addressSpaces i).width := by
  by_cases hi : i = t_park <;> simp [embWith, prependBank, hi]

/-- Setting `r0` rewrites the first scratch parameter of `embWith`. -/
@[simp] theorem set_embWith_r0 [DecidableEq ι] {t_park : ι} {v0 v1 v : ℕ} {x : Data ι r} :
    (embWith t_park v0 v1 x).set r0 v = embWith t_park v v1 x := by
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

private theorem set_embWith_r1 [DecidableEq ι] {t_park : ι} {v0 v1 v : ℕ} {x : Data ι r} :
    (embWith t_park v0 v1 x).set r1 v = embWith t_park v0 v x := by
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

private theorem setAddressSpace_embWith_ne [DecidableEq ι] {t_park t : ι} (hne : t ≠ t_park)
    (v0 v1 : ℕ) (x : Data ι r) (b : AddressSpace) :
    (embWith t_park v0 v1 x).setAddressSpace t b =
      embWith t_park v0 v1 (x.setAddressSpace t b) := by
  refine Data.ext rfl ?_
  simp [embWith, Data.setAddressSpace, Function.update_of_ne hne.symm, Function.update_comm hne]

private theorem setAddressSpace_embWith_park [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ)
    (x : Data ι r) (b : AddressSpace) :
    (embWith t_park v0 v1 x).setAddressSpace t_park (prependBank x.regs b) =
      embWith t_park v0 v1 (x.setAddressSpace t_park b) := by
  refine Data.ext rfl ?_
  simp [embWith, Data.setAddressSpace]

private theorem decode_embWith [DecidableEq ι] (t_park : ι) (v0 v1 : ℕ) (x : Data ι r) :
    decode t_park (embWith t_park v0 v1 x) = x := by
  refine Data.ext (funext fun j => ?_) ?_
  · simp [decode, prependBank]
  · simp [decode, embWith]

/-- `decode` is an unconditional left inverse of `emb`. -/
@[simp] theorem decode_emb [DecidableEq ι] (t_park : ι) (x : Data ι r) :
    decode t_park (emb t_park x) = x :=
  decode_embWith t_park 0 0 x

private theorem embWith_injective [DecidableEq ι] (t_park : ι) (f0 f1 : Data ι r → ℕ) :
    Function.Injective fun x => embWith t_park (f0 x) (f1 x) x := fun _ _ h => by
  simpa only [decode_embWith] using congrArg (decode (r := r) t_park) h

/-- `emb t_park` is unconditionally injective. -/
theorem emb_injective [DecidableEq ι] (t_park : ι) :
    Function.Injective (emb (ι := ι) (r := r) t_park) :=
  embWith_injective t_park (fun _ => 0) (fun _ => 0)

/-- `embCond t_park c` is unconditionally injective. -/
theorem embCond_injective [DecidableEq ι] (t_park : ι) (c : Cond r) :
    Function.Injective (embCond (ι := ι) t_park c) :=
  embWith_injective t_park (fun x => x.regs (condRegs c).1) (fun x => x.regs (condRegs c).2)

/-- `condOp c` on `embCond t_park c x` agrees with `c` on `x`. -/
theorem condOp_holds [DecidableEq ι] (t_park : ι) (c : Cond r) (x : Data ι r) :
    (condOp c).Holds ⟨(embCond t_park c x).regs, fun _ => 0⟩ ↔
      c.Holds ⟨x.regs, fun _ => 0⟩ := by
  cases c <;> rfl

private theorem shiftPeak_max [DecidableEq ι] (r : ℕ) (t_park : ι) (p₁ p₂ : ι → ℕ) :
    (fun i => max (shiftPeak r t_park p₁ i) (shiftPeak r t_park p₂ i)) =
      shiftPeak r t_park (fun i => max (p₁ i) (p₂ i)) := by
  funext i
  by_cases hi : i = t_park <;> simp [shiftPeak, hi]

/-- `shiftPeak` is monotone in pointwise ordering. -/
theorem shiftPeak_mono [DecidableEq ι] {r : ℕ} {t_park : ι} {p₁ p₂ : ι → ℕ}
    (h : ∀ i, p₁ i ≤ p₂ i) (i : ι) :
    shiftPeak r t_park p₁ i ≤ shiftPeak r t_park p₂ i := by
  by_cases hi : i = t_park
  · simp [shiftPeak, hi, h t_park]
  · simp [shiftPeak, hi, h i]

/-- `emb t_park x` is bounded at width `w` when `x` is and `t_park` is at least `w` bits wide. -/
theorem emb_bounded [DecidableEq ι] {w : ℕ} {t_park : ι} {x : Data ι r}
    (hx : x.Bounded w) (hwid : w ≤ (x.addressSpaces t_park).width) :
    (emb t_park x).Bounded w := by
  refine ⟨fun i => by fin_cases i <;> exact fits_zero w, fun i => ?_⟩
  by_cases hi : i = t_park
  · subst hi
    simpa [emb, embWith] using (hx.2 i).prependBank (fun j => (hx.1 j).mono hwid)
  · simpa [emb, embWith, Function.update_of_ne hi] using hx.2 i

/-! ## Gadgets and structured `r`-to-`2` compiler -/

private def addOp (φ : exactAdditive.Simulates B) (d i j : Fin 2) : Op σ B 2 :=
  let sym : exactAdditive.Op := ⟨.bin .add, List.mem_cons_self⟩
  .alu (φ.map sym) d (fun a => ![i, j] (Fin.cast (φ.arity_map sym) a))

private def subOp (φ : exactAdditive.Simulates B) (d i j : Fin 2) : Op σ B 2 :=
  let sym : exactAdditive.Op := ⟨.bin .sub, List.mem_cons_of_mem _ List.mem_cons_self⟩
  .alu (φ.map sym) d (fun a => ![i, j] (Fin.cast (φ.arity_map sym) a))

/-- Load parked virtual register `j` from `t_park` into physical `dst` (2 ops). -/
def loadReg (t_park : ι) (j : Fin r) (dst : Fin 2) : Code σ B 2 :=
  .seq (.op (.const dst j.val)) (.op (.load dst t_park dst))

private def storeReg (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (j : Fin r) (val tmp : Fin 2) : Code σ B 2 :=
  .seq (.op (.const tmp j.val)) (.op (.store t_park hwp tmp val))

/-- Clear both physical scratch registers to `0` (2 ops). -/
def clearScratch : Code σ B 2 :=
  .seq (.op (.const r0 0)) (.op (.const r1 0))

/-- Store `r0` into virtual slot `d` via `r1`, then clear `r0` and `r1` (4 ops). -/
def storeAndClear (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (d : Fin r) : Code σ B 2 :=
  .seq (storeReg t_park hwp d r0 r1) clearScratch

/-- Load the two operands of `c` into `r0` and `r1` (4 ops). -/
def loadCond (t_park : ι) (c : Cond r) : Code σ B 2 :=
  .seq (loadReg t_park (condRegs c).1 r0) (loadReg t_park (condRegs c).2 r1)

/-- Compile a data op to at most `9` instructions on `2` registers with cleared exit scratch. -/
def compileOp [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) : Op σ B r → Code σ B 2
  | .const d v => .seq (.op (.const r0 v)) (storeAndClear t_park hwp d)
  | .copy d s => .seq (loadReg t_park s r0) (storeAndClear t_park hwp d)
  | .alu f d args =>
    .seq (if h0 : 0 < B.Arity f then loadReg t_park (args ⟨0, h0⟩) r0 else .skip)
      (.seq (if h1 : 1 < B.Arity f then loadReg t_park (args ⟨1, h1⟩) r1 else .skip)
        (.seq (.op (.alu f r0 (fun i => if i.val = 0 then r0 else r1)))
          (storeAndClear t_park hwp d)))
  | .load d t a =>
    if t = t_park then
      .seq (loadReg t_park a r0)
        (.seq (.op (.const r1 r))
          (.seq (.op (addOp φ r0 r0 r1))
            (.seq (.op (.load r0 t r0)) (storeAndClear t_park hwp d))))
    else
      .seq (loadReg t_park a r0)
        (.seq (.op (.load r0 t r0)) (storeAndClear t_park hwp d))
  | .store t ht a s =>
    if t = t_park then
      .seq (loadReg t_park a r0)
        (.seq (.op (.const r1 r))
          (.seq (.op (addOp φ r0 r0 r1))
            (.seq (loadReg t_park s r1)
              (.seq (.op (.store t ht r0 r1)) clearScratch))))
    else
      .seq (loadReg t_park a r0)
        (.seq (loadReg t_park s r1)
          (.seq (.op (.store t ht r0 r1)) clearScratch))
  | .grow d t ht =>
    if t = t_park then
      .seq (.op (.grow r0 t ht))
        (.seq (.op (.const r1 r))
          (.seq (.op (subOp φ r0 r0 r1)) (storeAndClear t_park hwp d)))
    else
      .seq (.op (.grow r0 t ht)) (storeAndClear t_park hwp d)
  | .shrink t ht => .op (.shrink t ht)
  | .addressSpaceLen d t =>
    if t = t_park then
      .seq (.op (.addressSpaceLen r0 t))
        (.seq (.op (.const r1 r))
          (.seq (.op (subOp φ r0 r0 r1)) (storeAndClear t_park hwp d)))
    else
      .seq (.op (.addressSpaceLen r0 t)) (storeAndClear t_park hwp d)
  | .addressSpaceWidth d t =>
    .seq (.op (.addressSpaceWidth r0 t)) (storeAndClear t_park hwp d)

/-- Compile a `rand` atom (7 ops). -/
@[expose] def compileRand (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (dst src : Fin r) : Code σ B 2 :=
  .seq (loadReg t_park src r0)
    (.seq (.rand r0 r0) (storeAndClear t_park hwp dst))

/-- Compile a primitive atom to `2`-register code. -/
@[expose] def compileAtom [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) : Atom σ B r → Code σ B 2
  | .op o => compileOp t_park hwp φ o
  | .rand dst src => compileRand t_park hwp dst src

/-- Wrap a compiled loop body with entry scratch clearing and exit guard loading. -/
@[expose] def compileLoopBody (t_park : ι) (c : Cond r) (body' : Code σ B 2) : Code σ B 2 :=
  .seq clearScratch (.seq body' (loadCond t_park c))

/-- Compile structured `Code σ B r` to `Code σ B 2` parking virtual registers in `t_park`. -/
@[expose] def compileCode [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) : Code σ B r → Code σ B 2
  | Cslib.Program.Code.skip => .skip
  | Cslib.Program.Code.op a => compileAtom t_park hwp φ a
  | Cslib.Program.Code.seq c₁ c₂ =>
    .seq (compileCode t_park hwp φ c₁) (compileCode t_park hwp φ c₂)
  | Cslib.Program.Code.branch c pos neg =>
    .seq (loadCond t_park c)
      (.branch (condOp c)
        (.seq clearScratch (compileCode t_park hwp φ pos))
        (.seq clearScratch (compileCode t_park hwp φ neg)))
  | Cslib.Program.Code.loop c body =>
    .seq (loadCond t_park c)
      (.seq (.loop (condOp c) (compileLoopBody t_park c (compileCode t_park hwp φ body)))
        clearScratch)
  | Cslib.Program.Code.loopUntil c body =>
    .seq (loadCond t_park c)
      (.seq (.loopUntil (condOp c) (compileLoopBody t_park c (compileCode t_park hwp φ body)))
        clearScratch)

/-! ### Static properties of compiled code -/

private theorem compileOp_size_le [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) (o : Op σ B r) :
    (compileOp t_park hwp φ o).size ≤ dilation := by
  cases o with
  | alu f d args =>
    by_cases h0 : 0 < B.Arity f <;> by_cases h1 : 1 < B.Arity f <;>
      simp [compileOp, h0, h1, loadReg, storeAndClear, storeReg, clearScratch, dilation]
  | load _ t _ | store t _ _ _ | grow _ t _ | addressSpaceLen _ t =>
    by_cases ht : t = t_park <;>
      simp [compileOp, ht, loadReg, storeAndClear, storeReg, clearScratch, dilation]
  | _ => simp [compileOp, loadReg, storeAndClear, storeReg, clearScratch, dilation]

private theorem compileAtom_size_le [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) (a : Atom σ B r) :
    (compileAtom t_park hwp φ a).size ≤ dilation := by
  cases a with
  | op o => exact compileOp_size_le t_park hwp φ o
  | rand =>
    simp [compileAtom, compileRand, loadReg, storeAndClear, storeReg, clearScratch, dilation]

/-- Compiling `c` multiplies its assembled size by at most `dilation`. -/
theorem compileCode_size_le [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (c : Code σ B r) :
    (compileCode t_park hwp φ c).size ≤ dilation * c.size := by
  induction c with
  | skip => simp [compileCode]
  | op a => simpa [compileCode] using compileAtom_size_le t_park hwp φ a
  | seq _ _ ih₁ ih₂ =>
    simp only [compileCode, Cslib.Program.Code.size, Nat.mul_add]
    exact Nat.add_le_add ih₁ ih₂
  | branch _ _ _ ihp ihn =>
    simp only [compileCode, loadCond, loadReg, clearScratch, Cslib.Program.Code.size]
    simp only [dilation] at ihp ihn ⊢
    omega
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [compileCode, compileLoopBody, loadCond, loadReg, clearScratch,
      Cslib.Program.Code.size]
    simp only [dilation] at ih ⊢
    omega

private theorem nrw_loadReg {t_park : ι} {j : Fin r} {dst : Fin 2} :
    ¬(loadReg (σ := σ) (B := B) t_park j dst).ReadsWidth := by
  simp [loadReg, Op.ReadsWidth]

private theorem nrw_clearScratch : ¬(clearScratch : Code σ B 2).ReadsWidth := by
  simp [clearScratch, Op.ReadsWidth]

private theorem nrw_storeAndClear {t_park : ι} {hwp : (σ t_park).canWrite = true} {d : Fin r} :
    ¬(storeAndClear (B := B) t_park hwp d).ReadsWidth := by
  simp [storeAndClear, storeReg, nrw_clearScratch, Op.ReadsWidth]

private theorem nrw_loadCond {t_park : ι} {c : Cond r} :
    ¬(loadCond (σ := σ) (B := B) t_park c).ReadsWidth := by
  simp [loadCond, nrw_loadReg]

private theorem nrw_exactAdditive (φ : exactAdditive.Simulates B) (sym : exactAdditive.Op) :
    ¬B.ReadsWidth (φ.map sym) := fun h => by
  have hr := φ.readsWidth_of_map sym h
  rcases sym with ⟨f, hf⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> cases hr

private theorem compileOp_not_readsWidth [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) {o : Op σ B r}
    (ho : ¬o.ReadsWidth) : ¬(compileOp t_park hwp φ o).ReadsWidth := by
  cases o with
  | const | addressSpaceWidth => simp [compileOp, nrw_storeAndClear, Op.ReadsWidth]
  | copy => simp [compileOp, nrw_loadReg, nrw_storeAndClear]
  | shrink => simp [compileOp, Op.ReadsWidth]
  | alu f _ _ =>
    have hf : ¬B.ReadsWidth f := ho
    by_cases h0 : 0 < B.Arity f <;> by_cases h1 : 1 < B.Arity f <;>
      simp [compileOp, h0, h1, nrw_loadReg, nrw_storeAndClear, Op.ReadsWidth, hf]
  | load _ t _ =>
    by_cases ht : t = t_park
    · simpa [compileOp, ht, addOp, nrw_loadReg, nrw_storeAndClear, Op.ReadsWidth] using
        nrw_exactAdditive φ _
    · simp [compileOp, ht, nrw_loadReg, nrw_storeAndClear, Op.ReadsWidth]
  | store t _ _ _ =>
    by_cases ht : t = t_park
    · simpa [compileOp, ht, addOp, nrw_loadReg, nrw_clearScratch, Op.ReadsWidth] using
        nrw_exactAdditive φ _
    · simp [compileOp, ht, nrw_loadReg, nrw_clearScratch, Op.ReadsWidth]
  | grow _ t _ | addressSpaceLen _ t =>
    by_cases ht : t = t_park
    · simpa [compileOp, ht, subOp, nrw_storeAndClear, Op.ReadsWidth] using nrw_exactAdditive φ _
    · simp [compileOp, ht, nrw_storeAndClear, Op.ReadsWidth]

private theorem compileAtom_not_readsWidth [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) {a : Atom σ B r}
    (ha : ¬a.ReadsWidth) : ¬(compileAtom t_park hwp φ a).ReadsWidth := by
  cases a with
  | op _ => exact compileOp_not_readsWidth t_park hwp φ ha
  | rand =>
    simp [compileAtom, compileRand, nrw_loadReg, nrw_storeAndClear]

/-- Compilation does not introduce CPU-register-width reads. -/
theorem compileCode_not_readsWidth [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) {c : Code σ B r}
    (hc : ¬c.ReadsWidth) : ¬(compileCode t_park hwp φ c).ReadsWidth := by
  induction c with
  | skip => simp [compileCode]
  | op a => exact compileAtom_not_readsWidth t_park hwp φ fun hr => hc ⟨a, by simp, hr⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := not_or.mp (mt (Code.readsWidth_seq _ _).mpr hc)
    simp [compileCode, ih₁ h₁, ih₂ h₂]
  | branch _ _ _ ihp ihn =>
    obtain ⟨hp, hn⟩ := not_or.mp (mt (Code.readsWidth_branch _ _ _).mpr hc)
    simp [compileCode, nrw_loadCond, nrw_clearScratch, ihp hp, ihn hn]
  | loop _ _ ih | loopUntil _ _ ih =>
    simp [compileCode, compileLoopBody, nrw_loadCond, nrw_clearScratch, ih hc]

/-! ## Gadget and per-atom `CodeExecPeak` proofs -/

section Exec

variable [DecidableEq ι]

private def FlatExec (w : ℕ) (c : Code σ B 2) (x y : Data ι 2) (n : ℕ) : Prop :=
  CodeExecPeak w c x (fun z pk => z = y ∧ ∀ i, pk i = (x.addressSpaces i).frontier) n ∧
    ∀ i, (y.addressSpaces i).frontier = (x.addressSpaces i).frontier

private theorem FlatExec.skip {w : ℕ} {x : Data ι 2} :
    FlatExec (σ := σ) (B := B) w .skip x x 0 :=
  ⟨.skip ⟨rfl, fun _ => rfl⟩, fun _ => rfl⟩

private theorem FlatExec.of_eval {w : ℕ} {o : Op σ B 2} {x y : Data ι 2}
    (he : o.eval w x = some y)
    (hfr : ∀ i, (y.addressSpaces i).frontier = (x.addressSpaces i).frontier) :
    FlatExec w (.op o) x y 1 :=
  ⟨.op he ⟨rfl, fun i => by simp [hfr i]⟩, hfr⟩

private theorem FlatExec.seq {w n₁ n₂ : ℕ} {c₁ c₂ : Code σ B 2} {x y z : Data ι 2}
    (h₁ : FlatExec w c₁ x y n₁) (h₂ : FlatExec w c₂ y z n₂) :
    FlatExec w (.seq c₁ c₂) x z (n₁ + n₂) :=
  ⟨CodeExecPeak.seq_eq_same h₁.1 (fun i => (h₁.2 i).symm.le)
    (h₂.1.mono (fun _ _ ⟨hu, hp⟩ => ⟨hu, fun i => (hp i).trans (h₁.2 i)⟩) le_rfl),
    fun i => (h₂.2 i).trans (h₁.2 i)⟩

private theorem FlatExec.toPeak {w n m : ℕ} {t_park : ι} {v0 v1 : ℕ} {x : Data ι r}
    {c : Code σ B 2} {y : Data ι 2} (h : FlatExec w c (embWith t_park v0 v1 x) y n) (hn : n ≤ m) :
    CodeExecPeak w c (embWith t_park v0 v1 x)
      (fun z pk => z = y ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) m :=
  h.1.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, funext fun i => (hp i).trans (embWith_frontier ..)⟩) hn

private theorem eval_addOp {w : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin 2) (x : Data ι 2)
    (hfit : Fits w (x.regs i + x.regs j)) :
    (addOp (σ := σ) φ d i j).eval w x = some (x.set d (x.regs i + x.regs j)) :=
  Op.eval_mapSimulates_of_some φ
    (o := .alu (B := exactAdditive) ⟨.bin .add, List.mem_cons_self⟩ d ![i, j])
    (Data.put_eq_some.mpr ⟨hfit, rfl⟩)

private theorem eval_subOp {w : ℕ} (φ : exactAdditive.Simulates B) (d i j : Fin 2) (x : Data ι 2)
    (hle : x.regs j ≤ x.regs i) (hfit : Fits w (x.regs i - x.regs j)) :
    (subOp (σ := σ) φ d i j).eval w x = some (x.set d (x.regs i - x.regs j)) :=
  Op.eval_mapSimulates_of_some φ
    (o := .alu (B := exactAdditive) ⟨.bin .sub, List.mem_cons_of_mem _ List.mem_cons_self⟩
      d ![i, j])
    (by
      change (BinOp.sub.evalExact (x.regs i) (x.regs j)).bind (x.put w d) = _
      simp [BinOp.evalExact, hle, Data.put_eq_some, hfit])

private theorem const_r0_flat {w v v0 v1 : ℕ} {t_park : ι} {x : Data ι r} (hv : Fits w v) :
    FlatExec (σ := σ) (B := B) w (.op (.const r0 v))
      (embWith t_park v0 v1 x) (embWith t_park v v1 x) 1 :=
  .of_eval (Data.put_eq_some.mpr ⟨hv, set_embWith_r0⟩) fun _ => rfl

private theorem const_r1_flat {w v v0 v1 : ℕ} {t_park : ι} {x : Data ι r} (hv : Fits w v) :
    FlatExec (σ := σ) (B := B) w (.op (.const r1 v))
      (embWith t_park v0 v1 x) (embWith t_park v0 v x) 1 :=
  .of_eval (Data.put_eq_some.mpr ⟨hv, set_embWith_r1⟩) fun _ => rfl

private theorem add_r0_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r}
    (φ : exactAdditive.Simulates B) (hv : Fits w (v0 + v1)) :
    FlatExec (σ := σ) w (.op (addOp φ r0 r0 r1))
      (embWith t_park v0 v1 x) (embWith t_park (v0 + v1) v1 x) 1 :=
  .of_eval ((eval_addOp φ r0 r0 r1 _ hv).trans (congrArg some set_embWith_r0)) fun _ => rfl

private theorem sub_r0_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r}
    (φ : exactAdditive.Simulates B) (hle : v1 ≤ v0) (hv : Fits w (v0 - v1)) :
    FlatExec (σ := σ) w (.op (subOp φ r0 r0 r1))
      (embWith t_park v0 v1 x) (embWith t_park (v0 - v1) v1 x) 1 :=
  .of_eval ((eval_subOp φ r0 r0 r1 _ hle hv).trans (congrArg some set_embWith_r0)) fun _ => rfl

private theorem read_park_slot {v0 v1 : ℕ} {t_park : ι} {x : Data ι r} (j : Fin r) :
    ((embWith t_park v0 v1 x).addressSpaces t_park).read? j.val = some (x.regs j) := by
  have hlt : j.val < (x.addressSpaces t_park).frontier + r := Nat.lt_add_left _ j.isLt
  simp [prependBank, AddressSpace.read?, hlt]

private theorem loadReg_r0_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r} {j : Fin r}
    (hr : Fits w r) (hv : Fits w (x.regs j)) :
    FlatExec (σ := σ) (B := B) w (loadReg t_park j r0)
      (embWith t_park v0 v1 x) (embWith t_park (x.regs j) v1 x) 2 := by
  have he : (Op.load (σ := σ) (B := B) r0 t_park r0).eval w (embWith t_park j.val v1 x) =
      some (embWith t_park (x.regs j) v1 x) := by
    change (((embWith t_park j.val v1 x).addressSpaces t_park).read? j.val).bind _ = _
    rw [read_park_slot j, Option.bind_some, Data.put_eq_some]
    exact ⟨hv, set_embWith_r0⟩
  exact (const_r0_flat (by fits [j.isLt])).seq (.of_eval he fun _ => rfl)

private theorem loadReg_r1_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r} {j : Fin r}
    (hr : Fits w r) (hv : Fits w (x.regs j)) :
    FlatExec (σ := σ) (B := B) w (loadReg t_park j r1)
      (embWith t_park v0 v1 x) (embWith t_park v0 (x.regs j) x) 2 := by
  have he : (Op.load (σ := σ) (B := B) r1 t_park r1).eval w (embWith t_park v0 j.val x) =
      some (embWith t_park v0 (x.regs j) x) := by
    change (((embWith t_park v0 j.val x).addressSpaces t_park).read? j.val).bind _ = _
    rw [read_park_slot j, Option.bind_some, Data.put_eq_some]
    exact ⟨hv, set_embWith_r1⟩
  exact (const_r1_flat (by fits [j.isLt])).seq (.of_eval he fun _ => rfl)

private theorem clearScratch_flat {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r} :
    FlatExec (σ := σ) (B := B) w clearScratch (embWith t_park v0 v1 x) (emb t_park x) 2 :=
  (const_r0_flat (fits_zero w)).seq (const_r1_flat (fits_zero w))

private theorem storeReg_flat {w v0 v1 : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {x : Data ι r} {d : Fin r} (hr : Fits w r)
    (hv : Fits (x.addressSpaces t_park).width v0) :
    FlatExec (B := B) w (storeReg t_park hwp d r0 r1)
      (embWith t_park v0 v1 x) (embWith t_park v0 d.val (x.set d v0)) 2 := by
  have hlt : d.val < (x.addressSpaces t_park).frontier + r := Nat.lt_add_left _ d.isLt
  have hst : (Op.store (σ := σ) (B := B) t_park hwp r1 r0).eval w (embWith t_park v0 d.val x) =
      some (embWith t_park v0 d.val (x.set d v0)) := by
    change (((embWith t_park v0 d.val x).addressSpaces t_park).write? d.val v0).map _ = _
    simp [embWith, prependBank, AddressSpace.write?, hlt, hv, Data.setAddressSpace,
      Data.set, update_prependMem_lt]
  exact (const_r1_flat (by fits [d.isLt])).seq
    (.of_eval hst fun i => by simp [embWith_frontier, Data.set])

private theorem storeAndClear_flat {w v0 v1 : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {x : Data ι r} {d : Fin r} (hr : Fits w r) (hv : Fits w v0)
    (hwid : w ≤ (x.addressSpaces t_park).width) :
    FlatExec (B := B) w (storeAndClear t_park hwp d)
      (embWith t_park v0 v1 x) (emb t_park (x.set d v0)) 4 :=
  (storeReg_flat hr (hv.mono hwid)).seq clearScratch_flat

private theorem loadCond_flat {w : ℕ} {t_park : ι} {x : Data ι r} {c : Cond r}
    (hr : Fits w r) (hregs : ∀ j, Fits w (x.regs j)) :
    FlatExec (σ := σ) (B := B) w (loadCond t_park c) (emb t_park x) (embCond t_park c x) 4 :=
  (loadReg_r0_flat hr (hregs _)).seq (loadReg_r1_flat hr (hregs _))

/-- Forward `CodeExecPeak` spec for loading a virtual register into `r0` from `emb t_park x`. -/
theorem loadReg_r0_execPeak {w : ℕ} {t_park : ι} {x : Data ι r} {j : Fin r}
    (hr : Fits w r) (hv : Fits w (x.regs j)) :
    CodeExecPeak (σ := σ) (B := B) w (loadReg t_park j r0) (emb t_park x)
      (fun z pk => z = embWith t_park (x.regs j) 0 x ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) 2 :=
  (loadReg_r0_flat hr hv).toPeak le_rfl

/-- Forward `CodeExecPeak` spec for `storeAndClear`. -/
theorem storeAndClear_execPeak {w v0 v1 : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {x : Data ι r} {d : Fin r} (hr : Fits w r) (hv : Fits w v0)
    (hwid : w ≤ (x.addressSpaces t_park).width) :
    CodeExecPeak (B := B) w (storeAndClear t_park hwp d) (embWith t_park v0 v1 x)
      (fun z pk => z = emb t_park (x.set d v0) ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) 4 :=
  (storeAndClear_flat hr hv hwid).toPeak le_rfl

/-- Forward `CodeExecPeak` spec for `loadCond`. -/
theorem loadCond_execPeak {w : ℕ} {t_park : ι} {x : Data ι r} {c : Cond r}
    (hr : Fits w r) (hregs : ∀ j, Fits w (x.regs j)) :
    CodeExecPeak (σ := σ) (B := B) w (loadCond t_park c) (emb t_park x)
      (fun z pk => z = embCond t_park c x ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) 4 :=
  (loadCond_flat hr hregs).toPeak le_rfl

/-- Forward `CodeExecPeak` spec for `clearScratch`. -/
theorem clearScratch_execPeak {w v0 v1 : ℕ} {t_park : ι} {x : Data ι r} :
    CodeExecPeak (σ := σ) (B := B) w clearScratch (embWith t_park v0 v1 x)
      (fun z pk => z = emb t_park x ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) 2 :=
  clearScratch_flat.toPeak le_rfl

/-- Per-state compilation precondition: registers fit `w` and `t_park` cells are at least `w` bits
wide. -/
@[expose] def OkState (w : ℕ) (t_park : ι) (x : Data ι r) : Prop :=
  (∀ j, Fits w (x.regs j)) ∧ w ≤ (x.addressSpaces t_park).width

private theorem eval_okState {w : ℕ} {t_park : ι} {o : Op σ B r} {x y : Data ι r}
    (hx : OkState w t_park x) (he : o.eval w x = some y) : OkState w t_park y :=
  ⟨Op.eval_regs_fits hx.1 he, (Op.eval_width_eq he t_park).symm ▸ hx.2⟩

private theorem eval_alu_loaded {w v : ℕ} {t_park : ι} {x : Data ι r}
    {f : B.Op} {args : Fin (B.Arity f) → Fin r} {v0 v1 : ℕ}
    (hAr : B.Arity f ≤ 2)
    (h0 : ∀ h : 0 < B.Arity f, v0 = x.regs (args ⟨0, h⟩))
    (h1 : ∀ h : 1 < B.Arity f, v1 = x.regs (args ⟨1, h⟩))
    (hint : B.interp w f (x.regs ∘ args) = some v) (hfit : Fits w v) :
    (Op.alu (σ := σ) f r0 (fun i => if i.val = 0 then r0 else r1)).eval w
      (embWith t_park v0 v1 x) = some (embWith t_park v v1 x) := by
  have hargs : ((embWith t_park v0 v1 x).regs ∘ fun i : Fin (B.Arity f) =>
      if i.val = 0 then r0 else r1) = x.regs ∘ args := by
    funext ⟨iv, hiv⟩
    rcases iv with _ | _ | iv
    · simp [embWith, r0, h0 hiv]
    · simp [embWith, r1, h1 hiv]
    · omega
  rw [Op.eval, hargs, hint, Option.bind_some, Data.put_eq_some]
  exact ⟨hfit, set_embWith_r0⟩

private theorem compileAlu_exec {w v : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {f : B.Op} {d : Fin r} {args : Fin (B.Arity f) → Fin r}
    {x : Data ι r} (hAr : B.Arity f ≤ 2) (hr : Fits w r) (hok : OkState w t_park x)
    (hint : B.interp w f (x.regs ∘ args) = some v) (hv : Fits w v) :
    CodeExecPeak w (compileOp t_park hwp φ (.alu f d args)) (emb t_park x)
      (fun z pk => z = emb t_park (x.set d v) ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) dilation := by
  have mk {v0 v1 : ℕ} (h0 : ∀ h : 0 < B.Arity f, v0 = x.regs (args ⟨0, h⟩))
      (h1 : ∀ h : 1 < B.Arity f, v1 = x.regs (args ⟨1, h⟩)) :
      FlatExec (σ := σ) w (.seq (.op (.alu f r0 (fun i => if i.val = 0 then r0 else r1)))
          (storeAndClear t_park hwp d))
        (embWith t_park v0 v1 x) (emb t_park (x.set d v)) 5 :=
    (FlatExec.of_eval (eval_alu_loaded hAr h0 h1 hint hv) fun _ => rfl).seq
      (storeAndClear_flat hr hv hok.2)
  by_cases hc0 : 0 < B.Arity f <;> by_cases hc1 : 1 < B.Arity f
  · simp only [compileOp, hc0, hc1, ↓reduceDIte]
    exact ((loadReg_r0_flat hr (hok.1 _)).seq ((loadReg_r1_flat hr (hok.1 _)).seq
      (mk (fun _ => rfl) (fun _ => rfl)))).toPeak (by decide)
  · simp only [compileOp, hc0, hc1, ↓reduceDIte]
    exact ((loadReg_r0_flat hr (hok.1 _)).seq (FlatExec.skip.seq
      (mk (fun _ => rfl) (fun h => absurd h hc1)))).toPeak (by decide)
  · omega
  · simp only [compileOp, hc0, hc1, ↓reduceDIte]
    exact (FlatExec.skip.seq (FlatExec.skip.seq
      (mk (fun h => absurd h hc0) (fun h => absurd h hc1)))).toPeak (by decide)

private theorem compileLoad_exec {w L v : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {d a : Fin r} {x : Data ι r}
    (hfit : Fits w (L + r)) (hok : OkState w t_park x) (hL : (x.addressSpaces t_park).frontier ≤ L)
    (hrd : (x.addressSpaces t).read? (x.regs a) = some v) (hv : Fits w v) :
    CodeExecPeak w (compileOp t_park hwp φ (.load d t a)) (emb t_park x)
      (fun z pk => z = emb t_park (x.set d v) ∧
        pk = shiftPeak r t_park (fun i => (x.addressSpaces i).frontier)) dilation := by
  have hr : Fits w r := by fits
  by_cases hte : t = t_park
  · subst hte
    obtain ⟨hlt, rfl⟩ := AddressSpace.read?_eq_some.mp hrd
    have hadd : Fits w (x.regs a + r) := by fits
    have hld : FlatExec (σ := σ) (B := B) w (.op (.load r0 t r0))
        (embWith t (x.regs a + r) r x) (embWith t ((x.addressSpaces t).mem (x.regs a)) r x) 1 :=
      .of_eval (by
        change (((embWith t (x.regs a + r) r x).addressSpaces t).read? (x.regs a + r)).bind _ = _
        rw [embWith_park, AddressSpace.read?_eq_some.mpr
          ⟨Nat.add_lt_add_right hlt r, prependMem_add ..⟩, Option.bind_some, Data.put_eq_some]
        exact ⟨hv, set_embWith_r0⟩) fun _ => rfl
    simp only [compileOp, ↓reduceIte]
    exact ((loadReg_r0_flat hr (hok.1 a)).seq ((const_r1_flat hr).seq ((add_r0_flat φ hadd).seq
      (hld.seq (storeAndClear_flat hr hv hok.2))))).toPeak (by decide)
  · have hld : FlatExec (σ := σ) (B := B) w (.op (.load r0 t r0))
        (embWith t_park (x.regs a) 0 x) (embWith t_park v 0 x) 1 :=
      .of_eval (by
        change (((embWith t_park (x.regs a) 0 x).addressSpaces t).read? (x.regs a)).bind _ = _
        rw [embWith_ne hte, hrd, Option.bind_some, Data.put_eq_some]
        exact ⟨hv, set_embWith_r0⟩) fun _ => rfl
    simp only [compileOp, hte, ↓reduceIte]
    exact ((loadReg_r0_flat hr (hok.1 a)).seq
      (hld.seq (storeAndClear_flat hr hv hok.2))).toPeak (by decide)

private theorem compileStore_exec {w L : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {ht : (σ t).canWrite = true} {φ : exactAdditive.Simulates B} {a s : Fin r} {x : Data ι r}
    {b' : AddressSpace} (hfit : Fits w (L + r)) (hok : OkState w t_park x)
    (hL : (x.addressSpaces t_park).frontier ≤ L)
    (hwr : (x.addressSpaces t).write? (x.regs a) (x.regs s) = some b') :
    CodeExecPeak w (compileOp t_park hwp φ (.store t ht a s)) (emb t_park x)
      (fun z pk => z = emb t_park (x.setAddressSpace t b') ∧
        pk = shiftPeak r t_park (fun i => (x.addressSpaces i).frontier)) dilation := by
  have hr : Fits w r := by fits
  have hfr' : ∀ i, ((x.setAddressSpace t b').addressSpaces i).frontier =
      (x.addressSpaces i).frontier := by
    obtain ⟨_, _, rfl⟩ := AddressSpace.write?_eq_some.mp hwr
    intro i
    by_cases hi : i = t <;> simp [Data.setAddressSpace, hi]
  by_cases hte : t = t_park
  · subst hte
    obtain ⟨hlt, hsv, rfl⟩ := AddressSpace.write?_eq_some.mp hwr
    let b' : AddressSpace := ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier,
      Function.update (x.addressSpaces t).mem (x.regs a) (x.regs s)⟩
    have hadd : Fits w (x.regs a + r) := by fits
    have hwrp : (prependBank x.regs (x.addressSpaces t)).write? (x.regs a + r) (x.regs s) =
        some (prependBank x.regs b') := by
      rw [AddressSpace.write?_eq_some]
      exact ⟨Nat.add_lt_add_right hlt r, hsv, by simp [prependBank, b', update_prependMem_add]⟩
    have hst : FlatExec (B := B) w (.op (.store t ht r0 r1))
        (embWith t (x.regs a + r) (x.regs s) x)
        (embWith t (x.regs a + r) (x.regs s) (x.setAddressSpace t b')) 1 :=
      .of_eval (by
        change (((embWith t (x.regs a + r) (x.regs s) x).addressSpaces t).write?
          (x.regs a + r) (x.regs s)).map _ = _
        rw [embWith_park, hwrp, Option.map_some, setAddressSpace_embWith_park])
        fun i => by simp [embWith_frontier, b', hfr']
    simp only [compileOp, ↓reduceIte]
    exact ((loadReg_r0_flat hr (hok.1 a)).seq ((const_r1_flat hr).seq ((add_r0_flat φ hadd).seq
      ((loadReg_r1_flat hr (hok.1 s)).seq (hst.seq clearScratch_flat))))).toPeak (by decide)
  · have hst : FlatExec (B := B) w (.op (.store t ht r0 r1))
        (embWith t_park (x.regs a) (x.regs s) x)
        (embWith t_park (x.regs a) (x.regs s) (x.setAddressSpace t b')) 1 :=
      .of_eval (by
        change (((embWith t_park (x.regs a) (x.regs s) x).addressSpaces t).write?
          (x.regs a) (x.regs s)).map _ = _
        rw [embWith_ne hte, hwr, Option.map_some, setAddressSpace_embWith_ne hte])
        fun i => by simp [embWith_frontier, hfr']
    simp only [compileOp, hte, ↓reduceIte]
    exact ((loadReg_r0_flat hr (hok.1 a)).seq ((loadReg_r1_flat hr (hok.1 s)).seq
      (hst.seq clearScratch_flat))).toPeak (by decide)

private theorem compileShrink_exec {w : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {ht : (σ t).canShrink = true} {φ : exactAdditive.Simulates B} {x : Data ι r}
    {b' : AddressSpace} (hpp : (x.addressSpaces t).pop? = some b') :
    CodeExecPeak w (compileOp (r := r) t_park hwp φ (.shrink t ht)) (emb t_park x)
      (fun z pk => z = emb t_park (x.setAddressSpace t b') ∧
        pk = shiftPeak r t_park (fun i =>
          max (x.addressSpaces i).frontier
            ((x.setAddressSpace t b').addressSpaces i).frontier)) dilation := by
  have he : (Op.shrink (B := B) t ht).eval w (emb t_park x) =
      some (emb t_park (x.setAddressSpace t b')) := by
    by_cases hte : t = t_park
    · subst hte
      obtain ⟨h1, rfl⟩ := AddressSpace.pop?_eq_some.mp hpp
      let b' : AddressSpace := ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier - 1,
        Function.update (x.addressSpaces t).mem ((x.addressSpaces t).frontier - 1) 0⟩
      have hpp' : (prependBank x.regs (x.addressSpaces t)).pop? =
          some (prependBank x.regs b') := by
        have hf : (x.addressSpaces t).frontier + r - 1 =
            (x.addressSpaces t).frontier - 1 + r := by omega
        rw [AddressSpace.pop?_eq_some]
        refine ⟨Nat.le_add_right_of_le h1, ?_⟩
        simp [prependBank, b', hf, update_prependMem_add]
      rw [Op.eval, emb, embWith_park, hpp', Option.map_some, setAddressSpace_embWith_park]
      rfl
    · rw [Op.eval, emb, embWith_ne hte, hpp, Option.map_some, setAddressSpace_embWith_ne hte]
      rfl
  exact (CodeExecPeak.op he ⟨rfl, by
    simpa only [emb, embWith_frontier] using shiftPeak_max r t_park _ _⟩).mono_bound (by decide)

private theorem compileLen_exec {w L : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {d : Fin r} {x : Data ι r}
    (hfit : Fits w (L + r)) (hok : OkState w t_park x) (hL : (x.addressSpaces t_park).frontier ≤ L)
    (hf : Fits w (x.addressSpaces t).frontier) :
    CodeExecPeak w (compileOp t_park hwp φ (.addressSpaceLen d t)) (emb t_park x)
      (fun z pk => z = emb t_park (x.set d (x.addressSpaces t).frontier) ∧
        pk = shiftPeak r t_park (fun i => (x.addressSpaces i).frontier)) dilation := by
  have hr : Fits w r := by fits
  by_cases hte : t = t_park
  · subst hte
    have hfr : Fits w ((x.addressSpaces t).frontier + r) := by fits
    have hlen : FlatExec (σ := σ) (B := B) w (.op (.addressSpaceLen r0 t))
        (emb t x) (embWith t ((x.addressSpaces t).frontier + r) 0 x) 1 :=
      .of_eval (by
        rw [Op.eval, emb, embWith_park, Data.put_eq_some]
        exact ⟨hfr, set_embWith_r0⟩) fun _ => rfl
    have hsub := sub_r0_flat (σ := σ) (t_park := t) (x := x) φ
      (Nat.le_add_left r (x.addressSpaces t).frontier) (by simpa only [Nat.add_sub_cancel] using hf)
    rw [Nat.add_sub_cancel] at hsub
    simp only [compileOp, ↓reduceIte]
    exact (hlen.seq ((const_r1_flat hr).seq (hsub.seq
      (storeAndClear_flat hr hf hok.2)))).toPeak (by decide)
  · have hlen : FlatExec (σ := σ) (B := B) w (.op (.addressSpaceLen r0 t))
        (emb t_park x) (embWith t_park (x.addressSpaces t).frontier 0 x) 1 :=
      .of_eval (by
        rw [Op.eval, emb, embWith_ne hte, Data.put_eq_some]
        exact ⟨hf, set_embWith_r0⟩) fun _ => rfl
    simp only [compileOp, hte, ↓reduceIte]
    exact (hlen.seq (storeAndClear_flat hr hf hok.2)).toPeak (by decide)

private theorem compileGrow_park_exec {w L : ℕ} {t : ι} {hwp : (σ t).canWrite = true}
    {φ : exactAdditive.Simulates B} {d : Fin r} {ht : (σ t).canGrow = true} {x : Data ι r}
    {b' : AddressSpace} (hfit : Fits w (L + r)) (hok : OkState w t x)
    (hgfit : Fits w ((x.addressSpaces t).frontier + 1))
    (hL1 : (x.addressSpaces t).frontier + 1 ≤ L)
    (hpush0 : (x.addressSpaces t).push? 0 = some b') :
    CodeExecPeak w (compileOp t hwp φ (.grow d t ht)) (emb t x)
      (fun z pk => z = emb t ((x.setAddressSpace t b').set d (x.addressSpaces t).frontier) ∧
        pk = shiftPeak r t (fun i => ((x.setAddressSpace t b').addressSpaces i).frontier))
      dilation := by
  have hr : Fits w r := by fits
  obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp hpush0
  let b' : AddressSpace := ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier + 1,
    Function.update (x.addressSpaces t).mem (x.addressSpaces t).frontier 0⟩
  have hgfit' : Fits w (((emb t x).addressSpaces t).frontier + 1) := by
    simp only [emb, embWith_park, prependBank]
    fits
  simp only [compileOp, ↓reduceIte]
  refine (CodeExecPeak.grow_seq hgfit' (n := 6) ?_).mono_bound (by decide)
  have hpb : (⟨((emb t x).addressSpaces t).width,
      ((emb t x).addressSpaces t).frontier + 1,
      Function.update ((emb t x).addressSpaces t).mem
        ((emb t x).addressSpaces t).frontier 0⟩ : AddressSpace) =
      prependBank x.regs b' := by
    simp only [emb, embWith_park, prependBank, b', update_prependMem_add]
    exact congrArg (AddressSpace.mk _ · _) (Nat.add_right_comm ..)
  have hmid : ((emb t x).setAddressSpace t (prependBank x.regs b')).set r0
        ((emb t x).addressSpaces t).frontier =
      embWith t ((x.addressSpaces t).frontier + r) 0 (x.setAddressSpace t b') := by
    rw [emb, embWith_park, setAddressSpace_embWith_park, set_embWith_r0]
    rfl
  rw [hpb, hmid]
  have hf : Fits w (x.addressSpaces t).frontier := by fits
  have hsub := sub_r0_flat (σ := σ) (t_park := t) (x := x.setAddressSpace t b') φ
    (Nat.le_add_left r _) (by simpa only [Nat.add_sub_cancel] using hf)
  rw [Nat.add_sub_cancel] at hsub
  have hw' : w ≤ ((x.setAddressSpace t b').addressSpaces t).width := by
    simpa [Data.setAddressSpace, b'] using hok.2
  exact ((const_r1_flat hr).seq (hsub.seq (storeAndClear_flat hr hf hw'))).toPeak le_rfl

private theorem compileGrow_exec {w L : ℕ} {t_park t : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} {d : Fin r} {ht : (σ t).canGrow = true} {x : Data ι r}
    {b' : AddressSpace} (hfit : Fits w (L + r)) (hok : OkState w t_park x)
    (hgfit : Fits w ((x.addressSpaces t).frontier + 1))
    (hL : ((x.setAddressSpace t b').addressSpaces t_park).frontier ≤ L)
    (hpush0 : (x.addressSpaces t).push? 0 = some b') :
    CodeExecPeak w (compileOp t_park hwp φ (.grow d t ht)) (emb t_park x)
      (fun z pk =>
        z = emb t_park ((x.setAddressSpace t b').set d (x.addressSpaces t).frontier) ∧
        pk = shiftPeak r t_park (fun i =>
          max (x.addressSpaces i).frontier
            ((x.setAddressSpace t b').addressSpaces i).frontier)) dilation := by
  have hmax : (fun i => max (x.addressSpaces i).frontier
      ((x.setAddressSpace t b').addressSpaces i).frontier) =
      fun i => ((x.setAddressSpace t b').addressSpaces i).frontier := by
    obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp hpush0
    funext i
    by_cases hi : i = t <;> simp [Data.setAddressSpace, hi]
  rw [hmax]
  by_cases hte : t = t_park
  · subst hte
    have hL1 : (x.addressSpaces t).frontier + 1 ≤ L := by
      obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp hpush0
      simpa [Data.setAddressSpace] using hL
    exact compileGrow_park_exec hfit hok hgfit hL1 hpush0
  · have hr : Fits w r := by fits
    have hgfit' : Fits w (((emb t_park x).addressSpaces t).frontier + 1) := by
      rwa [emb, embWith_ne hte]
    simp only [compileOp, hte, ↓reduceIte]
    refine (CodeExecPeak.grow_seq hgfit' (n := 4) ?_).mono_bound (by decide)
    rw [emb, embWith_ne hte, (AddressSpace.push?_eq_some.mp hpush0).2,
      setAddressSpace_embWith_ne hte, set_embWith_r0]
    have hf : Fits w (x.addressSpaces t).frontier := by fits
    have hw' : w ≤ ((x.setAddressSpace t b').addressSpaces t_park).width := by
      simpa [Data.setAddressSpace, Function.update_of_ne (Ne.symm hte)] using hok.2
    exact storeAndClear_execPeak hr hf hw'

private theorem compileOp_exec {w L : ℕ} {t_park : ι} {hwp : (σ t_park).canWrite = true}
    {φ : exactAdditive.Simulates B} (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (hfit : Fits w (L + r))
    {o : Op σ B r} {x y : Data ι r} (hok : OkState w t_park x)
    (hL : max (x.addressSpaces t_park).frontier (y.addressSpaces t_park).frontier ≤ L)
    (he : o.eval w x = some y) :
    CodeExecPeak w (compileOp t_park hwp φ o) (emb t_park x)
      (fun z pk => z = emb t_park y ∧
        pk = shiftPeak r t_park (fun t =>
          max (x.addressSpaces t).frontier (y.addressSpaces t).frontier)) dilation := by
  have hr : Fits w r := by fits
  have hLx : (x.addressSpaces t_park).frontier ≤ L := (Nat.le_max_left _ _).trans hL
  cases o with
  | const _ _ =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
    simpa only [compileOp, emb, Data.set, max_self] using
      ((const_r0_flat hv).seq (storeAndClear_flat hr hv hok.2)).toPeak (by decide)
  | copy _ s =>
    cases he
    simpa only [compileOp, emb, Data.set, max_self] using
      ((loadReg_r0_flat hr (hok.1 s)).seq
        (storeAndClear_flat hr (hok.1 s) hok.2)).toPeak (by decide)
  | alu f _ _ =>
    obtain ⟨v, hint, hput⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
    simpa only [Data.set, max_self] using compileAlu_exec (hArity f) hr hok hint hv
  | load =>
    obtain ⟨_, hrd, hput⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
    simpa only [Data.set, max_self] using compileLoad_exec hfit hok hLx hrd hv
  | store _ _ _ _ =>
    have hle i := Op.eval_frontier_le_of_ne_grow he (t := i) (fun _ _ h => nomatch h)
    obtain ⟨_, hwr, rfl⟩ := Option.map_eq_some_iff.mp he
    exact (compileStore_exec hfit hok hLx hwr).mono (fun _ _ ⟨hz, hp⟩ =>
      ⟨hz, hp.trans (congrArg _ (funext fun i => (Nat.max_eq_left (hle i)).symm))⟩) le_rfl
  | grow =>
    obtain ⟨hgf, _, hpush, rfl⟩ := Op.eval_grow_eq_some.mp he
    exact compileGrow_exec hfit hok hgf ((Nat.le_max_right _ _).trans hL) hpush
  | shrink =>
    obtain ⟨_, hpp, rfl⟩ := Option.map_eq_some_iff.mp he
    exact compileShrink_exec hpp
  | addressSpaceLen =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp he
    simpa only [Data.set, max_self] using compileLen_exec hfit hok hLx hf
  | addressSpaceWidth _ t =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp he
    have hw0 : FlatExec (σ := σ) (B := B) w (.op (.addressSpaceWidth r0 t))
        (emb t_park x) (embWith t_park (x.addressSpaces t).width 0 x) 1 :=
      .of_eval (by
        rw [Op.eval, emb, embWith_width, Data.put_eq_some]
        exact ⟨hf, set_embWith_r0⟩) fun _ => rfl
    simpa only [compileOp, emb, Data.set, max_self] using
      (hw0.seq (storeAndClear_flat hr hf hok.2)).toPeak (by decide)

/-- Target postcondition threading the source postcondition, frontier dominance, and `OkState`
under embedding map `g`. -/
@[expose] def LiftedPost (w : ℕ) (t_park : ι) (post : Data ι r → (ι → ℕ) → Prop)
    (g : Data ι r → Data ι 2) (z : Data ι 2) (pk' : ι → ℕ) : Prop :=
  ∃ y pk, post y pk ∧ (∀ i, (y.addressSpaces i).frontier ≤ pk i) ∧
    OkState w t_park y ∧ z = g y ∧ pk' = shiftPeak r t_park pk

/-! ### Control-flow lifting and full `CodeExecPeak` simulation -/

private theorem post_lifted_max {w : ℕ} {t_park : ι} {post : Data ι r → (ι → ℕ) → Prop}
    {g₂ : Data ι r → Data ι 2} {pk : ι → ℕ} {y : Data ι r}
    (hypost : post y pk) (hfy : ∀ i, (y.addressSpaces i).frontier ≤ pk i)
    (hoky : OkState w t_park y) {z : Data ι 2} {pk₂ : ι → ℕ}
    (hz : z = g₂ y) (hpk₂ : pk₂ = shiftPeak r t_park (fun i => (y.addressSpaces i).frontier)) :
    LiftedPost w t_park post g₂ z (fun i => max (shiftPeak r t_park pk i) (pk₂ i)) :=
  ⟨y, pk, hypost, hfy, hoky, hz, funext fun i => by
    rw [hpk₂, Nat.max_eq_left (shiftPeak_mono hfy i)]⟩

private theorem lifted_join {w L n₂ : ℕ} {t_park : ι} {c₂ : Code σ B 2}
    {mid post : Data ι r → (ι → ℕ) → Prop} {g₁ g₂ : Data ι r → Data ι 2}
    (hpost : ∀ z pk, post z pk → pk t_park ≤ L)
    (h₂ : ∀ y pk₁, mid y pk₁ → OkState w t_park y →
      (∀ z (pk₂ : ι → ℕ), post z (fun t => max (pk₁ t) (pk₂ t)) → pk₂ t_park ≤ L) →
      CodeExecPeak w c₂ (g₁ y)
        (LiftedPost w t_park (fun z pk₂ => post z (fun t => max (pk₁ t) (pk₂ t))) g₂) n₂) :
    ∀ z pk₁, LiftedPost w t_park mid g₁ z pk₁ →
      CodeExecPeak w c₂ z
        (fun u pk₂ => LiftedPost w t_park post g₂ u (fun t => max (pk₁ t) (pk₂ t))) n₂ := by
  rintro _ _ ⟨y, pk₁, hy, _, hoky, rfl, rfl⟩
  refine (h₂ y pk₁ hy hoky fun z pk₂ hz =>
    (Nat.le_max_right _ _).trans (hpost z _ hz)).mono ?_ le_rfl
  rintro _ _ ⟨z, pk₂, hzp, hfz, hokz, hze, rfl⟩
  exact ⟨z, _, hzp, fun i => (hfz i).trans (Nat.le_max_right _ _), hokz, hze, shiftPeak_max ..⟩

private theorem mid_le {w L n₂ : ℕ} {t_park : ι} {c₂ : Code σ B r}
    {mid post : Data ι r → (ι → ℕ) → Prop} (hpost : ∀ z pk, post z pk → pk t_park ≤ L)
    (htail : ∀ y pk₁, mid y pk₁ →
      CodeExecPeak w c₂ y (fun z pk₂ => post z (fun t => max (pk₁ t) (pk₂ t))) n₂) :
    ∀ y pk₁, mid y pk₁ → pk₁ t_park ≤ L := fun y pk₁ hy => by
  obtain ⟨z, pk₂, hz⟩ := (htail y pk₁ hy).exists_post
  exact (Nat.le_max_left _ _).trans (hpost z _ hz)

private theorem prepend_flat {w n₁ n₂ : ℕ} {c₁ c₂ : Code σ B 2} {x y : Data ι 2}
    {post : Data ι 2 → (ι → ℕ) → Prop} (hf : FlatExec w c₁ x y n₁)
    (hc : CodeExecPeak w c₂ y post n₂) : CodeExecPeak w (.seq c₁ c₂) x post (n₁ + n₂) :=
  CodeExecPeak.seq_eq_same hf.1 (fun i => (hf.2 i).symm.le) hc

private theorem wrap_loop_exec {w n : ℕ} {t_park : ι} {c : Cond r} {loopC : Code σ B 2}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hr : Fits w r) (hok : OkState w t_park x) (hn : 1 ≤ n)
    (hl : CodeExecPeak w loopC (embCond t_park c x)
      (LiftedPost w t_park post (embCond t_park c)) (dilation * n - 6)) :
    CodeExecPeak w (.seq (loadCond t_park c) (.seq loopC clearScratch)) (emb t_park x)
      (LiftedPost w t_park post (emb t_park)) (dilation * n) :=
  (prepend_flat (loadCond_flat hr hok.1) (hl.seq fun _ _ ⟨y, pk, hyp, hfy, hoky, hz, hpk⟩ => by
    subst hz
    subst hpk
    exact clearScratch_execPeak.mono
      (fun _ _ ⟨hz, hpk₂⟩ => post_lifted_max hyp hfy hoky hz hpk₂)
      le_rfl)).mono_bound (by
        dsimp only [dilation]
        omega)

private theorem branch_lift_exec {w n cost : ℕ} {t_park : ι} {c : Cond r}
    {pos' neg' br' : Code σ B 2} {x : Data ι r} {post : Data ι 2 → (ι → ℕ) → Prop}
    (hr : Fits w r) (hok : OkState w t_park x) (hc1 : 1 ≤ cost) (hc2 : cost ≤ 2)
    (hbr : CodeExecPeak w br' (emb t_park x) post (dilation * n))
    (hctor : CodeExecPeak w (.seq clearScratch br') (embCond t_park c x) post (2 + dilation * n) →
      CodeExecPeak w (.branch (condOp c) pos' neg') (embCond t_park c x) post
        (2 + dilation * n + cost)) :
    CodeExecPeak w (.seq (loadCond t_park c) (.branch (condOp c) pos' neg')) (emb t_park x) post
      (dilation * (n + cost)) :=
  (prepend_flat (loadCond_flat hr hok.1)
    (hctor (prepend_flat clearScratch_flat hbr))).mono_bound (by
      dsimp only [dilation]
      omega)

private theorem loop_iter_lift_exec {w L n₁ n₂ : ℕ} {t_park : ι} {c : Cond r}
    {body' loopC : Code σ B 2} {x : Data ι r} {mid post : Data ι r → (ι → ℕ) → Prop}
    (hr : Fits w r) (hpost : ∀ z pk, post z pk → pk t_park ≤ L)
    (hb : CodeExecPeak w body' (emb t_park x) (LiftedPost w t_park mid (emb t_park))
      (dilation * n₁))
    (ihl : ∀ y pk₁, mid y pk₁ → OkState w t_park y →
      (∀ z (pk₂ : ι → ℕ), post z (fun t => max (pk₁ t) (pk₂ t)) → pk₂ t_park ≤ L) →
      CodeExecPeak w loopC (embCond t_park c y)
        (LiftedPost w t_park (fun z pk₂ => post z (fun t => max (pk₁ t) (pk₂ t)))
          (embCond t_park c)) (dilation * n₂ - 6))
    (hctor : ∀ {mid' post'},
      CodeExecPeak w (compileLoopBody t_park c body') (embCond t_park c x) mid'
        (2 + (dilation * n₁ + 4)) →
      (∀ y pk₁, mid' y pk₁ → CodeExecPeak w loopC y
        (fun z pk₂ => post' z (fun t => max (pk₁ t) (pk₂ t))) (dilation * n₂ - 6)) →
      CodeExecPeak w loopC (embCond t_park c x) post'
        ((2 + (dilation * n₁ + 4)) + (dilation * n₂ - 6) + 2)) :
    CodeExecPeak w loopC (embCond t_park c x) (LiftedPost w t_park post (embCond t_park c))
      (dilation * (n₁ + n₂ + 2) - 6) := by
  have hbody : CodeExecPeak w (compileLoopBody t_park c body') (embCond t_park c x)
      (LiftedPost w t_park mid (embCond t_park c)) (2 + (dilation * n₁ + 4)) :=
    prepend_flat clearScratch_flat (hb.seq fun _ _ ⟨y, pk, hyp, hfy, hoky, hz, hpk⟩ => by
      subst hz
      subst hpk
      exact (loadCond_execPeak hr hoky.1).mono
        (fun _ _ ⟨hz, hpk₂⟩ => post_lifted_max hyp hfy hoky hz hpk₂)
        le_rfl)
  exact (hctor hbody (lifted_join hpost ihl)).mono_bound (by
    dsimp only [dilation]
    omega)

private theorem lifted_mono {w : ℕ} {t_park : ι} {p₁ p₂ : Data ι r → (ι → ℕ) → Prop}
    {g : Data ι r → Data ι 2} (hpp : ∀ y pk, p₁ y pk → p₂ y pk) {z pk'} :
    LiftedPost w t_park p₁ g z pk' → LiftedPost w t_park p₂ g z pk' :=
  fun ⟨y, pk, hy, hf, hok, hz, hpk⟩ => ⟨y, pk, hpp y pk hy, hf, hok, hz, hpk⟩

private abbrev FullSpec (w : ℕ) (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (c : Code σ B r) (x : Data ι r)
    (post : Data ι r → (ι → ℕ) → Prop) (n : ℕ) : Prop :=
  CodeExecPeak w (compileCode t_park hwp φ c) (emb t_park x)
    (LiftedPost w t_park post (emb t_park)) (dilation * n) ∧
  match c with
  | Cslib.Program.Code.loop cond body => 1 ≤ n ∧
    CodeExecPeak w
      (.loop (condOp cond) (compileLoopBody t_park cond (compileCode t_park hwp φ body)))
      (embCond t_park cond x) (LiftedPost w t_park post (embCond t_park cond))
      (dilation * n - 6)
  | Cslib.Program.Code.loopUntil cond body => 1 ≤ n ∧
    CodeExecPeak w
      (.loopUntil (condOp cond) (compileLoopBody t_park cond (compileCode t_park hwp φ body)))
      (embCond t_park cond x) (LiftedPost w t_park post (embCond t_park cond))
      (dilation * n - 6)
  | _ => True

private theorem compileCode_execPeak_full {w L n : ℕ} {t_park : ι}
    {hwp : (σ t_park).canWrite = true} {φ : exactAdditive.Simulates B}
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (hfit : Fits w (L + r))
    {c : Code σ B r} {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hc : CodeExecPeak w c x post n) (hok : OkState w t_park x)
    (hpost : ∀ y pk, post y pk → pk t_park ≤ L) :
    FullSpec w t_park hwp φ c x post n := by
  have hr : Fits w r := by fits
  induction hc with
  | skip hp =>
    exact ⟨.skip ⟨_, _, hp, fun _ => le_rfl, hok, rfl,
      funext fun i => embWith_frontier ..⟩, trivial⟩
  | op he hp =>
    exact ⟨(compileOp_exec hArity hfit hok (hpost _ _ hp) he).mono
      (fun _ _ ⟨hz, hpk⟩ => ⟨_, _, hp, fun _ => Nat.le_max_right _ _,
        eval_okState hok he, hz, hpk⟩) (by simp), trivial⟩
  | seq _ h₂ ih₁ ih₂ =>
    exact ⟨((ih₁ hok (mid_le hpost h₂)).1.seq (lifted_join hpost
      fun y p hy hoky hp₂ => (ih₂ y p hy hoky hp₂).1)).mono_bound (Nat.mul_add ..).ge, trivial⟩
  | branch_pos hcd _ ih =>
    exact ⟨branch_lift_exec hr hok le_rfl (by decide) (ih hok hpost).1
      (CodeExecPeak.branch_pos ((condOp_holds ..).mpr hcd)), trivial⟩
  | branch_neg hcd _ ih =>
    exact ⟨branch_lift_exec hr hok (by decide) le_rfl (ih hok hpost).1
      (CodeExecPeak.branch_neg (mt (condOp_holds ..).mp hcd)), trivial⟩
  | @loop_exit cond body x post hcd hp =>
    have hin : CodeExecPeak w
        (.loop (condOp cond) (compileLoopBody t_park cond (compileCode t_park hwp φ body)))
        (embCond t_park cond x) (LiftedPost w t_park post (embCond t_park cond))
        (dilation * 2 - 6) :=
      (CodeExecPeak.loop_exit (mt (condOp_holds ..).mp hcd) ⟨x, _, hp, fun _ => le_rfl,
        hok, rfl, funext fun i => embWith_frontier ..⟩).mono_bound (by decide)
    exact ⟨wrap_loop_exec hr hok (by decide) hin, by decide, hin⟩
  | loop_iter hcd _ hl ihb ihl =>
    have hin := loop_iter_lift_exec hr hpost (ihb hok (mid_le hpost hl)).1
      (fun y p hy hoky hp₂ => (ihl y p hy hoky hp₂).2.2)
      (CodeExecPeak.loop_iter ((condOp_holds ..).mpr hcd))
    exact ⟨wrap_loop_exec hr hok (by omega) hin, by omega, hin⟩
  | @loopUntil_exit cond body x post hcd hp =>
    have hin : CodeExecPeak w
        (.loopUntil (condOp cond) (compileLoopBody t_park cond (compileCode t_park hwp φ body)))
        (embCond t_park cond x) (LiftedPost w t_park post (embCond t_park cond))
        (dilation * 1 - 6) :=
      (CodeExecPeak.loopUntil_exit ((condOp_holds ..).mpr hcd) ⟨x, _, hp, fun _ => le_rfl,
        hok, rfl, funext fun i => embWith_frontier ..⟩).mono_bound (by decide)
    exact ⟨wrap_loop_exec hr hok le_rfl hin, le_rfl, hin⟩
  | loopUntil_iter hcd _ hl ihb ihl =>
    have hin := loop_iter_lift_exec hr hpost (ihb hok (mid_le hpost hl)).1
      (fun y p hy hoky hp₂ => (ihl y p hy hoky hp₂).2.2)
      (CodeExecPeak.loopUntil_iter (mt (condOp_holds ..).mp hcd))
    exact ⟨wrap_loop_exec hr hok (by omega) hin, by omega, hin⟩
  | @mono c _ _ _ _ _ _ hpp hb ih =>
    obtain ⟨ho, hin⟩ := ih hok fun y p hy => hpost y p (hpp y p hy)
    have hbm := Nat.mul_le_mul_left dilation hb
    refine ⟨ho.mono (fun _ _ => lifted_mono hpp) hbm, ?_⟩
    cases c with
    | loop | loopUntil =>
      exact ⟨hin.1.trans hb,
        hin.2.mono (fun _ _ => lifted_mono hpp) (Nat.sub_le_sub_right hbm 6)⟩
    | _ => trivial

/-- Inner unrolled-loop execution for a compiled `while` loop, used by distributional lifting. -/
theorem compileLoop_execPeak {w L n : ℕ} (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (hfit : Fits w (L + r))
    {cond : Cond r} {body : Code σ B r} {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hok : OkState w t_park x) (hc : CodeExecPeak w (.loop cond body) x post n)
    (hpost : ∀ y pk, post y pk → pk t_park ≤ L) :
    1 ≤ n ∧ CodeExecPeak w
      (.loop (condOp cond) (compileLoopBody t_park cond (compileCode t_park hwp φ body)))
      (embCond t_park cond x) (LiftedPost w t_park post (embCond t_park cond))
      (dilation * n - 6) :=
  (compileCode_execPeak_full hArity hfit hc hok hpost).2

/-- Inner unrolled-loop execution for a compiled `until` loop, used by distributional lifting. -/
theorem compileLoopUntil_execPeak {w L n : ℕ} (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (hfit : Fits w (L + r))
    {cond : Cond r} {body : Code σ B r} {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hok : OkState w t_park x) (hc : CodeExecPeak w (.loopUntil cond body) x post n)
    (hpost : ∀ y pk, post y pk → pk t_park ≤ L) :
    1 ≤ n ∧ CodeExecPeak w
      (.loopUntil (condOp cond) (compileLoopBody t_park cond (compileCode t_park hwp φ body)))
      (embCond t_park cond x) (LiftedPost w t_park post (embCond t_park cond))
      (dilation * n - 6) :=
  (compileCode_execPeak_full hArity hfit hc hok hpost).2

/-- `CodeExecPeak` simulation retaining `OkState` and final-frontier dominance in `LiftedPost`. -/
theorem compileCode_execPeak_lifted {w L n : ℕ} (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (hfit : Fits w (L + r))
    {c : Code σ B r} {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hok : OkState w t_park x) (hc : CodeExecPeak w c x post n)
    (hpost : ∀ y pk, post y pk → pk t_park ≤ L) :
    CodeExecPeak w (compileCode t_park hwp φ c) (emb t_park x)
      (LiftedPost w t_park post (emb t_park)) (dilation * n) :=
  (compileCode_execPeak_full hArity hfit hc hok hpost).1

/-- `CodeExecPeak` simulation for `compileCode`: compiling `c` multiplies steps by at most
`dilation = 9` and shifts peak frontiers by `+ r` on `t_park`. -/
theorem compileCode_execPeak {w L n : ℕ} (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (hfit : Fits w (L + r))
    {c : Code σ B r} {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hregs : ∀ j, Fits w (x.regs j)) (hwid : w ≤ (x.addressSpaces t_park).width)
    (hc : CodeExecPeak w c x post n) (hpost : ∀ y pk, post y pk → pk t_park ≤ L) :
    CodeExecPeak w (compileCode t_park hwp φ c) (emb t_park x)
      (fun z pk' => ∃ y pk, post y pk ∧ z = emb t_park y ∧ pk' = shiftPeak r t_park pk)
      (dilation * n) :=
  (compileCode_execPeak_full hArity hfit hc ⟨hregs, hwid⟩ hpost).1.mono
    (fun _ _ ⟨y, pk, hp, _, _, hz, hpk⟩ => ⟨y, pk, hp, hz, hpk⟩) le_rfl

end Exec

/-! ## Unrolled prefix clear and prefix grow -/

private def clearPrefixAux (t_park : ι) (hwp : (σ t_park).canWrite = true) : ℕ → Code σ B 2
  | 0 => .skip
  | k + 1 =>
    .seq (clearPrefixAux t_park hwp k)
      (.seq (.op (.const r1 k)) (.op (.store t_park hwp r1 r0)))

/-- Clear parked prefix `[0, r)` assuming `r0 = 0`, restoring `r1 = 0` on exit. -/
def clearPrefix (t_park : ι) (hwp : (σ t_park).canWrite = true) : ℕ → Code σ B 2
  | 0 => .skip
  | k + 1 => .seq (clearPrefixAux t_park hwp (k + 1)) (.op (.const r1 0))

/-- Step cost of `clearPrefix t_park hwp r`. -/
@[expose] def clearCost : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * (k + 1) + 1

/-- Compile `c` and then zero the parked register prefix `[0, r)`. -/
@[expose] def compileWithClear [DecidableEq ι] (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (φ : exactAdditive.Simulates B) (c : Code σ B r) : Code σ B 2 :=
  .seq (compileCode t_park hwp φ c) (clearPrefix t_park hwp r)

private theorem clearPrefixAux_not_readsWidth (t_park : ι) (hwp : (σ t_park).canWrite = true)
    (k : ℕ) : ¬(clearPrefixAux (B := B) t_park hwp k).ReadsWidth := by
  induction k with
  | zero => simp [clearPrefixAux]
  | succ _ ih => simp [clearPrefixAux, ih, Op.ReadsWidth]

/-- `clearPrefix` does not read the CPU word width. -/
theorem clearPrefix_not_readsWidth (t_park : ι) (hwp : (σ t_park).canWrite = true) (k : ℕ) :
    ¬(clearPrefix (B := B) t_park hwp k).ReadsWidth := by
  cases k with
  | zero => simp [clearPrefix]
  | succ k => simp [clearPrefix, clearPrefixAux_not_readsWidth, Op.ReadsWidth]

/-- `compileWithClear` does not introduce CPU-register-width reads. -/
theorem compileWithClear_not_readsWidth [DecidableEq ι] (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B) {c : Code σ B r}
    (hc : ¬c.ReadsWidth) : ¬(compileWithClear t_park hwp φ c).ReadsWidth := by
  simp [compileWithClear, compileCode_not_readsWidth t_park hwp φ hc, clearPrefix_not_readsWidth]

private def zeroBelow (k : ℕ) (x : Data ι r) : Data ι r :=
  ⟨fun j => if j.val < k then 0 else x.regs j, x.addressSpaces⟩

private theorem clearPrefixAux_flat [DecidableEq ι] {w : ℕ} {t_park : ι}
    {hwp : (σ t_park).canWrite = true} {x : Data ι r} (hr : Fits w r) :
    ∀ k, k ≤ r → ∃ v1, FlatExec (B := B) w (clearPrefixAux t_park hwp k)
      (emb t_park x) (embWith t_park 0 v1 (zeroBelow k x)) (2 * k) := by
  intro k hk
  induction k with
  | zero =>
    have hx0 : zeroBelow 0 x = x := Data.ext (funext fun j => by simp [zeroBelow]) rfl
    exact ⟨0, hx0 ▸ FlatExec.skip⟩
  | succ k ih =>
    obtain ⟨v1, hv1⟩ := ih (Nat.le_of_succ_le hk)
    let jk : Fin r := ⟨k, hk⟩
    have hstep : (zeroBelow k x).set jk 0 = zeroBelow (k + 1) x := by
      refine Data.ext (funext fun j => ?_) rfl
      by_cases hjk : j = jk
      · subst hjk
        simp [Data.set, zeroBelow, jk]
      · have hne : j.val ≠ k := fun he => hjk (Fin.ext he)
        have hiff : j.val < k ↔ j.val < k + 1 := by omega
        simp [Data.set, Function.update_of_ne hjk, zeroBelow, hiff]
    refine ⟨k, ?_⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← hstep]
    exact hv1.seq (storeReg_flat (d := jk) hr (fits_zero _))

/-- Forward `CodeExecPeak` spec for clearing the parked prefix of `emb t_park x`. -/
theorem clearPrefix_execPeak [DecidableEq ι] {w : ℕ} (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (hr : Fits w r) (x : Data ι r) :
    CodeExecPeak (B := B) w (clearPrefix t_park hwp r) (emb t_park x)
      (fun z pk => z = embCleared t_park x ∧
        pk = shiftPeak r t_park (fun t => (x.addressSpaces t).frontier)) (clearCost r) := by
  rcases r with _ | k
  · have heq : embCleared t_park x = emb t_park x :=
      congrArg (emb t_park) (Data.ext (funext fun j => j.elim0) rfl)
    rw [heq]
    exact (FlatExec.skip (σ := σ) (B := B) (w := w) (x := embWith t_park 0 0 x)).toPeak le_rfl
  · obtain ⟨_, haux⟩ := clearPrefixAux_flat (σ := σ) (B := B) (hwp := hwp) (x := x) hr (k + 1)
      le_rfl
    have hzb : zeroBelow (k + 1) x = Data.init x.addressSpaces :=
      Data.ext (funext fun j => ite_eq_left j.isLt) rfl
    exact ((haux.seq (const_r1_flat (fits_zero w))).toPeak le_rfl).mono
      (fun _ _ ⟨hz, hpk⟩ => ⟨hz.trans (by simp [embCleared, emb, hzb]), hpk⟩) le_rfl

/-- `CodeExecPeak` simulation for `compileWithClear`, leaving parked slots zeroed at exit. -/
theorem compileWithClear_execPeak [DecidableEq ι] {w L n : ℕ} (t_park : ι)
    (hwp : (σ t_park).canWrite = true) (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (hfit : Fits w (L + r))
    {c : Code σ B r} {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hregs : ∀ j, Fits w (x.regs j)) (hwid : w ≤ (x.addressSpaces t_park).width)
    (hc : CodeExecPeak w c x post n) (hpost : ∀ y pk, post y pk → pk t_park ≤ L) :
    CodeExecPeak w (compileWithClear t_park hwp φ c) (emb t_park x)
      (fun z pk' => ∃ y pk, post y pk ∧ z = embCleared t_park y ∧ pk' = shiftPeak r t_park pk)
      (dilation * n + clearCost r) := by
  have hr : Fits w r := by fits
  exact (compileCode_execPeak_full hArity hfit hc ⟨hregs, hwid⟩ hpost).1.seq
    fun _ _ ⟨y, pk, hyp, hfy, _, hz, hpk⟩ => by
      subst hz
      subst hpk
      refine (clearPrefix_execPeak t_park hwp hr y).mono (fun _ _ ⟨hz, hpk₂⟩ => ?_) le_rfl
      exact ⟨y, pk, hyp, hz, funext fun i => by
        rw [hpk₂, Nat.max_eq_left (shiftPeak_mono hfy i)]⟩

private def growZeroAux (t_park : ι) (hg : (σ t_park).canGrow = true) : ℕ → Code σ B 2
  | 0 => .skip
  | k + 1 => .seq (growZeroAux t_park hg k) (.op (.grow r1 t_park hg))

/-- Grow `t_park` by `k` zero-initialized cells, leaving `r0` untouched and clearing `r1` to `0`
when `k > 0`. -/
def growZeroPrefix (t_park : ι) (hg : (σ t_park).canGrow = true) : ℕ → Code σ B 2
  | 0 => .skip
  | k + 1 => .seq (growZeroAux t_park hg (k + 1)) (.op (.const r1 0))

/-- Step cost and assembled size of `growZeroPrefix t_park hg k`. -/
@[expose] def growZeroCost : ℕ → ℕ
  | 0 => 0
  | k + 1 => k + 2

private theorem growZeroAux_size (t_park : ι) (hg : (σ t_park).canGrow = true) (k : ℕ) :
    (growZeroAux (B := B) t_park hg k).size = k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [growZeroAux, ih]

/-- The assembled size of `growZeroPrefix t_park hg k` equals `growZeroCost k`. -/
theorem growZeroPrefix_size (t_park : ι) (hg : (σ t_park).canGrow = true) (k : ℕ) :
    (growZeroPrefix (B := B) t_park hg k).size = growZeroCost k := by
  cases k with
  | zero => rfl
  | succ k => simp [growZeroPrefix, growZeroCost, growZeroAux_size]

private theorem growZeroAux_not_readsWidth (t_park : ι) (hg : (σ t_park).canGrow = true) (k : ℕ) :
    ¬(growZeroAux (B := B) t_park hg k).ReadsWidth := by
  induction k with
  | zero => simp [growZeroAux]
  | succ _ ih => simp [growZeroAux, ih, Op.ReadsWidth]

/-- `growZeroPrefix` does not read the CPU word width. -/
theorem growZeroPrefix_not_readsWidth (t_park : ι) (hg : (σ t_park).canGrow = true) (k : ℕ) :
    ¬(growZeroPrefix (B := B) t_park hg k).ReadsWidth := by
  cases k with
  | zero => simp [growZeroPrefix]
  | succ k => simp [growZeroPrefix, growZeroAux_not_readsWidth, Op.ReadsWidth]

private theorem growZeroAux_exec [DecidableEq ι] {w : ℕ} {t_park : ι}
    {hg : (σ t_park).canGrow = true} {st : AddressSpaceStore ι} :
    ∀ k, (0 < k → Fits w ((st t_park).frontier + k)) → ∃ v1',
      CodeExecPeak (B := B) w (growZeroAux t_park hg k) ⟨![0, 0], st⟩
        (fun u pk =>
          u = ⟨![0, v1'], Function.update st t_park
            ⟨(st t_park).width, (st t_park).frontier + k,
              clear (st t_park).mem (st t_park).frontier k⟩⟩ ∧
          ∀ i, pk i ≤ (u.addressSpaces i).frontier) k := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨0, .skip ⟨by simp [clear_zero], fun _ => le_rfl⟩⟩
  | succ k ih =>
    have hk' : Fits w ((st t_park).frontier + (k + 1)) := hk (Nat.succ_pos k)
    obtain ⟨vk, hih⟩ := ih fun _ => by fits
    let b := st t_park
    let bk : AddressSpace := ⟨b.width, b.frontier + k, clear b.mem b.frontier k⟩
    refine ⟨b.frontier + k, CodeExecPeak.seq_eq_le
      (y := ⟨![0, vk], Function.update st t_park bk⟩)
      (hih.mono (fun _ _ ⟨hu, hp⟩ => ⟨hu, fun i => hu ▸ hp i⟩) le_rfl) ?_⟩
    refine (CodeExecPeak.op_grow (by simpa [bk, b, Nat.add_assoc] using hk')).mono ?_ le_rfl
    rintro _ _ ⟨rfl, hpk⟩
    refine ⟨Data.ext (funext fun j => by
      fin_cases j <;> simp [Data.set, Data.setAddressSpace, bk, r1]) ?_, fun i => (hpk i).le⟩
    simp only [Data.set, Data.setAddressSpace, Function.update_self, Function.update_idem, bk, b,
      Nat.add_assoc, clear_succ]

private theorem growZeroPrefix_execPeak [DecidableEq ι] {w k : ℕ} (t_park : ι)
    (hg : (σ t_park).canGrow = true) {st : AddressSpaceStore ι}
    (hfit : 0 < k → Fits w ((st t_park).frontier + k)) :
    CodeExecPeak (B := B) w (growZeroPrefix t_park hg k) (Data.init st)
      (fun u pk =>
        u = ⟨![0, 0], Function.update st t_park
          ⟨(st t_park).width, (st t_park).frontier + k,
            clear (st t_park).mem (st t_park).frontier k⟩⟩ ∧
        pk = shiftPeak k t_park (fun t => (st t).frontier))
      (growZeroCost k) := by
  have hinit : (Data.init st : Data ι 2) = ⟨![0, 0], st⟩ :=
    Data.ext (funext fun j => by fin_cases j <;> rfl) rfl
  cases k with
  | zero =>
    refine .skip ⟨hinit.trans (by simp [clear_zero]), funext fun i => ?_⟩
    by_cases hi : i = t_park <;> simp [shiftPeak, Data.init, hi]
  | succ k =>
    obtain ⟨v1', haux⟩ := growZeroAux_exec (B := B) (hg := hg) (st := st) (k + 1) hfit
    let bk' : AddressSpace :=
      ⟨(st t_park).width, (st t_park).frontier + (k + 1),
        clear (st t_park).mem (st t_park).frontier (k + 1)⟩
    have hc1 := (CodeExecPeak.const (σ := σ) (B := B) (d := r1)
      (x := (⟨![0, v1'], Function.update st t_park bk'⟩ : Data ι 2)) (fits_zero w)).mono
      (post₂ := fun u pk => u = ⟨![0, 0], Function.update st t_park bk'⟩ ∧
        pk = shiftPeak (k + 1) t_park (fun t => (st t).frontier))
      (fun _ _ ⟨hy, hp⟩ => ⟨hy.trans (Data.ext (funext fun j => by fin_cases j <;> rfl) rfl),
        funext fun i => (hp i).trans (by
          by_cases hi : i = t_park <;> simp [shiftPeak, bk', hi])⟩) le_rfl
    exact hinit ▸ CodeExecPeak.seq_eq_le (n₁ := k + 1) (n₂ := 1)
      (haux.mono (fun _ _ ⟨hu, hp⟩ => ⟨hu, fun i => hu ▸ hp i⟩) le_rfl) hc1

/-- `growZeroPrefix` yields `emb t_park (Data.init st)` from `Data.init st`, unconditionally when
`r = 0` and whenever `t_park` is zero-filled and `(st t_park).frontier + r` fits in `w` bits when
`0 < r`. -/
theorem growZeroPrefix_init_execPeak [DecidableEq ι] {w : ℕ} (t_park : ι)
    (hg : (σ t_park).canGrow = true) {st : AddressSpaceStore ι}
    (hzero : 0 < r → ∀ a, (st t_park).mem a = 0)
    (hfit : 0 < r → Fits w ((st t_park).frontier + r)) :
    CodeExecPeak (B := B) w (growZeroPrefix t_park hg r) (Data.init st)
      (fun u pk => u = emb t_park (Data.init (r := r) st) ∧
        pk = shiftPeak r t_park (fun t => (st t).frontier))
      (growZeroCost r) := by
  refine (growZeroPrefix_execPeak t_park hg hfit).mono ?_ le_rfl
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨Data.ext rfl (congrArg (Function.update st t_park) ?_), rfl⟩
  refine AddressSpace.ext rfl rfl (funext fun a => ?_)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [clear_zero, prependBank, prependMem, Data.init]
  · by_cases ha : a < r <;> simp [clear, prependBank, prependMem, Data.init, ha, hzero hr]

/-- Allocate parked slots on a zero-filled `t_park` and run compiled `c` from `Data.init st`. -/
theorem prependGrow_execPeak [DecidableEq ι] {w L n : ℕ} (t_park : ι)
    (hg : (σ t_park).canGrow = true) (φ : exactAdditive.Simulates B)
    (hArity : ∀ f : B.Op, B.Arity f ≤ 2) (hfit : Fits w (L + r))
    {st : AddressSpaceStore ι} (hzero : ∀ a, (st t_park).mem a = 0)
    (hwid : w ≤ (st t_park).width) {c : Code σ B r} {post : Data ι r → (ι → ℕ) → Prop}
    (hc : CodeExecPeak w c (Data.init st) post n) (hpost : ∀ y pk, post y pk → pk t_park ≤ L) :
    CodeExecPeak w
      (.seq (growZeroPrefix t_park hg r)
        (compileCode t_park (AddressSpaceMode.canWrite_of_canGrow hg) φ c))
      (Data.init st)
      (fun z pk' => ∃ y pk, post y pk ∧ z = emb t_park y ∧ pk' = shiftPeak r t_park pk)
      (growZeroCost r + dilation * n) := by
  obtain ⟨_, _, hp₀, hle₀⟩ := hc.init_le_peak.exists_post
  have hfrL : (st t_park).frontier ≤ L := (hle₀ t_park).trans (hpost _ _ hp₀)
  exact CodeExecPeak.seq_eq_le
    ((growZeroPrefix_init_execPeak t_park hg (fun _ => hzero) (fun _ => by fits)).mono
      (fun _ _ ⟨hu, hp⟩ => ⟨hu, fun i => by
        rw [hp, emb, embWith_frontier]
        rfl⟩) le_rfl)
    (compileCode_execPeak t_park _ φ hArity hfit (fun _ => fits_zero w) hwid hc hpost)

/-! ## Examples -/

section Examples

open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact arity_le_two_exact)

private abbrev exSig : AddressSpaceSig Unit := fun _ => .readWrite .full

private abbrev exStore (wd : ℕ) : AddressSpaceStore Unit := fun _ => .empty wd

-- Boundary witness: `r = 0, w = 0` (`Fits 0 0` holds and `clearCost 0 = 0`).
private example :
    CodeExecPeak (σ := exSig) (B := .exact) 0
      (compileWithClear () rfl exactAdditiveSimExact (Code.skip : Code exSig .exact 0))
      (emb () (Data.init (r := 0) (exStore 0)))
      (fun z pk => z = Data.init (exStore 0) ∧ ∀ i, pk i = 0) 0 :=
  (compileWithClear_execPeak (L := 0) () rfl exactAdditiveSimExact arity_le_two_exact
    (fits_zero 0) (fun j => j.elim0) le_rfl
    (CodeExecPeak.skip (post := fun y pk => y = Data.init (exStore 0) ∧ ∀ i, pk i = 0)
      ⟨rfl, fun _ => rfl⟩)
    (fun _ _ ⟨_, hp⟩ => (hp ()).le)).mono
    (fun _ _ ⟨_, _, ⟨hy, hp⟩, hz, hpk⟩ => by
      subst hy
      subst hz
      subst hpk
      exact ⟨Data.ext (funext fun j => by fin_cases j <;> rfl)
        (funext fun ⟨⟩ => AddressSpace.ext rfl rfl (funext fun _ => rfl)),
        fun ⟨⟩ => by simp [shiftPeak, hp ()]⟩) le_rfl

-- Non-vacuity witness: grow-store-shrink on `t_park` with `r = 3, w = 4`, exercising
-- `prependGrow_execPeak` plus grow/shrink compilation on the parking port.
private abbrev exCode : Code exSig .exact 3 :=
  .seq (.op (.grow 0 () rfl)) (.seq (.op (.store () rfl 0 0)) (.op (.shrink () rfl)))

private example :
    CodeExecPeak (σ := exSig) (B := .exact) 4
      (.seq (growZeroPrefix () rfl 3) (compileCode () rfl exactAdditiveSimExact exCode))
      (Data.init (exStore 4))
      (fun z pk => (z.addressSpaces ()).frontier = 3 ∧ pk () ≤ 4)
      (growZeroCost 3 + dilation * 3) := by
  have hsrc : CodeExecPeak (σ := exSig) (B := .exact) 4 exCode (Data.init (r := 3) (exStore 4))
      (fun y pk => (y.addressSpaces ()).frontier = 0 ∧ pk () ≤ 1) 3 := by
    refine (CodeExecPeak.grow_seq (by decide : Fits 4 (0 + 1)) (n := 1 + 1) ?_).mono_bound le_rfl
    refine CodeExecPeak.seq_eq_same
      (CodeExecPeak.store (by simp [Data.set, Data.setAddressSpace])
        (by simp [Data.set, Data.setAddressSpace, Data.init, exStore, AddressSpace.empty]))
      (fun _ => rfl.le) ?_
    exact (CodeExecPeak.shrink (by simp [Data.set, Data.setAddressSpace])).mono
      (fun _ _ ⟨hy, hp⟩ => ⟨hy ▸ rfl, (hp ()).le⟩) le_rfl
  refine (prependGrow_execPeak (L := 1) () rfl exactAdditiveSimExact arity_le_two_exact
    (by decide : Fits 4 (1 + 3)) (fun _ => rfl) le_rfl hsrc (fun _ _ hp => hp.2)).mono ?_ le_rfl
  rintro _ _ ⟨y, pk, ⟨hyf, hpk1⟩, rfl, rfl⟩
  exact ⟨by simp [emb, prependBank, hyf], Nat.add_le_add_right hpk1 3⟩

end Examples

end Cslib.WordRAM.AddressSpace.RegisterReduce

end

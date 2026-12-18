/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Adapter
public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro

/-!
# Composable subroutine call lowering

This module lowers structured and flat callee programs over signature `σ_c`, basis `B`, and `r_c`
registers into caller programs over signature `σ_p`, basis `B`, and `r_p` registers using per-port
virtual address space adapters from `CslibFrontier.Computability.WordRAM.AddressSpace.Adapter` and
the shared macro-lowering bridge of `CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro`.

Non-interference (`Cslib.WordRAM.AddressSpace.AdaptersValid`) is stated semantically over owned
index sets on shared backing address spaces rather than forcing distinct backing indices. A caller
can therefore carve multiple disjoint writable fixed slices and a disjoint resizable tail slice out
of a single caller address space while also permitting unrestricted aliasing among read-only
adapters. Structured lowering via `Cslib.WordRAM.AddressSpace.adapterMacro` and
`CodeMacro.compileCode` preserves caller-populated callee registers on entry; callers construct a
strict (`q = 0`, `cExit = 0`) single-`rand` `SubprogSim` directly from
`Cslib.WordRAM.AddressSpace.adapterMacroSound` and
`Cslib.WordRAM.AddressSpace.adapterMacro_singleRand` using `CodeMacro.Sound.toSubprogSim`,
`CodeMacro.Sound.blockRel_entry`, and `CodeMacro.Sound.toSubprogSim_isSingleRand`, or lift
deterministic runs via `CodeMacro.Sound.compileCode_detReach`. Flat lowering
(`Cslib.WordRAM.AddressSpace.compileCall`) prepends a register-clearing prologue, delegates body
lowering to `CodeMacro.compileProg`, and appends a trailing self-loop trap for out-of-bounds
control flow, preserving `CallFrame` and `CallPeak` in `compileCall_sound`.

This module is original infrastructure and stays independent of
`Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.AdaptersValid`: injectivity, register, scratch, and parameter
  disjointness, and disjointness of every writable adapter's owned region from all other adapters on
  the same address space (including read-only ones; read-only adapters may freely overlap).
* `Cslib.WordRAM.AddressSpace.CallFrame`: whole-call preservation relation on caller registers,
  untouched address spaces, cell widths, boundedness, non-resizable frontiers, and cells outside
  writable adapter regions (with parameter-register projection `CallFrame.param_regs_eq`).
* `Cslib.WordRAM.AddressSpace.CallPeak`: whole-call caller peak-frontier summary relating callee
  peaks and virtual frontier deltas to caller peaks.
* `Cslib.WordRAM.AddressSpace.AdapterRel`: data-level simulation relation pairing callee register
  and view agreement with adapter invariants, `CallFrame`, and cofinite-tail frontier tracking
  relative to an entry caller state `x₀` (introduced at `x₀` by `AdapterRel.entry`).
* `Cslib.WordRAM.AddressSpace.adapterMacro`: `CodeMacro` translating port operations through
  `adapters`, forwarding `rand`, and renaming conditions directly via `Cond.rename`.
* `Cslib.WordRAM.AddressSpace.adapterMacroSound`: computable strict (`q = 0`) `CodeMacro.Sound`
  certificate for `adapterMacro` parameterized by a caller-supplied monotone `peakMap`.
* `Cslib.WordRAM.AddressSpace.compileCall`: flat subroutine lowering that clears mapped callee
  registers to `0`, runs `(adapterMacro adapters regMap).compileProg`, and appends a trailing
  self-loop trap for out-of-bounds control flow.

## Main results

* `Cslib.WordRAM.AddressSpace.adapterMacro_singleRand`: single-`rand` lowering certificate for
  `adapterMacro` within `dilation` total steps.
* `Cslib.WordRAM.AddressSpace.adapterMacro_compileCode_not_readsWidth`: preservation of
  `¬Code.ReadsWidth` for `(adapterMacro adapters regMap).compileCode`.
* `Cslib.WordRAM.AddressSpace.length_compileCall`,
  `Cslib.WordRAM.AddressSpace.compileCall_sound`: exact instruction count emitted by `compileCall`
  and `HaltsPeak`-to-`HaltsPeak` simulation within `r_c + dilation * bound + contBound` steps
  preserving `CallFrame` and `CallPeak`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

open Cslib.Program (Contains)

/-! ## Call validity, frame preservation, and peak summary -/

/-- Well-formedness and region-disjointness side conditions for compiling a subroutine call with
`adapters` and `regMap` from initial caller register file `initRegs`. Read-only adapters may alias
arbitrarily; distinct adapters sharing a backing address space must own disjoint cell indices
whenever at least one is writable. -/
structure AdaptersValid {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (initRegs : Fin r_p → ℕ) : Prop where
  /-- Distinct callee registers occupy distinct caller registers. -/
  regMap_inj : Function.Injective regMap
  /-- Mapped callee registers do not collide with any adapter's scratch set. -/
  scratch_disjoint_regs : ∀ i (c : Fin r_c), regMap c ∉ (adapters i).scratch
  /-- Mapped callee registers do not collide with any adapter's parameter registers. -/
  param_disjoint_regs : ∀ i (c : Fin r_c), regMap c ∉ (adapters i).paramRegs
  /-- Adapter scratch sets do not overwrite any adapter's parameter registers. -/
  param_disjoint_scratch : ∀ i j {r}, r ∈ (adapters i).paramRegs → r ∉ (adapters j).scratch
  /-- Writable adapters are index-disjoint from all other adapters targeting the same address space.
  -/
  region_disjoint : ∀ i j, i ≠ j → (σ_c i).canWrite = true →
    (adapters i).target = (adapters j).target →
    ∀ idx, ¬ ((adapters i).owns initRegs idx ∧ (adapters j).owns initRegs idx)

/-- Whole-call frame preservation relating caller machine data `x` on entry to `y` on exit. -/
structure CallFrame {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (x y : Data ι_p r_p) : Prop where
  /-- Caller registers outside `Set.range regMap` and all adapter scratch sets are unchanged. -/
  regs_eq : ∀ r, r ∉ Set.range regMap → (∀ i, r ∉ (adapters i).scratch) → y.regs r = x.regs r
  /-- Caller address spaces not targeted by any writable adapter are completely unchanged. -/
  untouched_addressSpaces : ∀ t, (∀ i, (σ_c i).canWrite = true → (adapters i).target ≠ t) →
    y.addressSpaces t = x.addressSpaces t
  /-- Every caller address space retains its initial cell width. -/
  width_eq : ∀ t, (y.addressSpaces t).width = (x.addressSpaces t).width
  /-- Every caller address space remains bounded when it starts bounded. -/
  bounded : ∀ t, (x.addressSpaces t).Bounded → (y.addressSpaces t).Bounded
  /-- Every caller address space without a resizable adapter retains its initial frontier. -/
  frontier_eq : ∀ t,
    (∀ i, (adapters i).target = t → (σ_c i).canGrow = false ∧ (σ_c i).canShrink = false) →
    (y.addressSpaces t).frontier = (x.addressSpaces t).frontier
  /-- Cells outside every writable adapter's owned region on `t` retain their initial values. -/
  unowned_mem_eq : ∀ t idx,
    (∀ i, (σ_c i).canWrite = true → (adapters i).target = t → ¬ (adapters i).owns x.regs idx) →
    (y.addressSpaces t).mem idx = (x.addressSpaces t).mem idx

/-- Under `AdaptersValid`, a `CallFrame` preserves every adapter's parameter registers. -/
theorem CallFrame.param_regs_eq {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    {adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p} {regMap : Fin r_c → Fin r_p}
    {x y : Data ι_p r_p} (hfr : CallFrame adapters regMap x y)
    (hv : AdaptersValid adapters regMap x.regs) (i : ι_c) {r : Fin r_p}
    (hr : r ∈ (adapters i).paramRegs) : y.regs r = x.regs r :=
  hfr.regs_eq r (fun ⟨c, hc⟩ => hv.param_disjoint_regs i c (hc ▸ hr))
    (fun j => hv.param_disjoint_scratch i j hr)

/-- Whole-call caller peak-frontier summary relating entry state `x`, exit state `y`, callee peak
frontiers `calleePeak`, and caller peak frontiers `callPeak`. -/
structure CallPeak {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p)
    (x y : Data ι_p r_p) (calleePeak : ι_c → ℕ) (callPeak : ι_p → ℕ) : Prop where
  /-- Each caller address space's call peak bounds both its entry frontier and its exit frontier. -/
  bounds : ∀ t,
    (x.addressSpaces t).frontier ≤ callPeak t ∧ (y.addressSpaces t).frontier ≤ callPeak t
  /-- Each caller address space lacking any growable adapter keeps its entry frontier as its peak.
  -/
  nonGrow_eq : ∀ t, (∀ i, (adapters i).target = t → (σ_c i).canGrow = false) →
    callPeak t = (x.addressSpaces t).frontier
  /-- When `i` is the sole resizable adapter targeting `t`, caller peak growth is bounded by `i`'s
  virtual peak increment above entry. -/
  unique_peak_le : ∀ {t i}, (adapters i).target = t →
    (∀ j, j ≠ i → (adapters j).target = t → (σ_c j).canGrow = false ∧ (σ_c j).canShrink = false) →
    callPeak t ≤ (x.addressSpaces t).frontier + (calleePeak i - ((adapters i).view x).frontier)
  /-- When `i` is the sole resizable adapter targeting `t`, the net caller frontier change equals
  `i`'s net virtual frontier change. -/
  unique_frontier_delta : ∀ {t i}, (adapters i).target = t →
    (∀ j, j ≠ i → (adapters j).target = t → (σ_c j).canGrow = false ∧ (σ_c j).canShrink = false) →
    (y.addressSpaces t).frontier + ((adapters i).view x).frontier =
      (x.addressSpaces t).frontier + ((adapters i).view y).frontier

/-- Data-level simulation relation pairing callee data `x₁` with caller data `x₂` relative to an
entry caller state `x₀`. The two cofinite-tail frontier fields capture that by
`MutatesOnly.frontier_suffix`, only a growable adapter owning a suffix `[N, ∞)` of `t` can change
`t`'s frontier. Under `AdaptersValid.region_disjoint`, at most one such adapter exists per backing
port `t`. -/
structure AdapterRel {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (x₀ : Data ι_p r_p) (x₁ : Data ι_c r_c) (x₂ : Data ι_p r_p) : Prop where
  /-- Mapped caller registers equal the corresponding callee registers. -/
  regs_eq : ∀ c, x₂.regs (regMap c) = x₁.regs c
  /-- Each adapter's view of `x₂` equals the corresponding callee address space. -/
  views_eq : ∀ i, (adapters i).view x₂ = x₁.addressSpaces i
  /-- Every adapter's geometry invariant holds on `x₂`. -/
  inv : ∀ i, (adapters i).inv x₂
  /-- Caller state `x₂` preserves `CallFrame` relative to entry state `x₀`. -/
  frame : CallFrame adapters regMap x₀ x₂
  /-- A backing port with no growable adapter owning a cofinite suffix of indices keeps its entry
  frontier. -/
  no_tail_frontier_eq : ∀ t,
    (∀ i, (adapters i).target = t → (σ_c i).canGrow = true →
      ¬∃ N, ∀ idx, N ≤ idx → (adapters i).owns x₀.regs idx) →
    (x₂.addressSpaces t).frontier = (x₀.addressSpaces t).frontier
  /-- When no other growable adapter targeting `t` owns a cofinite suffix of indices, `t`'s net
  frontier change equals `i`'s net virtual frontier change. -/
  frontier_delta : ∀ {t i}, (adapters i).target = t →
    (∀ j, j ≠ i → (adapters j).target = t → (σ_c j).canGrow = true →
      ¬∃ N, ∀ idx, N ≤ idx → (adapters j).owns x₀.regs idx) →
    (x₂.addressSpaces t).frontier + ((adapters i).view x₀).frontier =
      (x₀.addressSpaces t).frontier + ((adapters i).view x₂).frontier

/-- Establish `AdapterRel` at the entry caller state `x₀` itself from register agreement, view
agreement, and adapter invariants. -/
theorem AdapterRel.entry {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    {adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p} {regMap : Fin r_c → Fin r_p}
    {x₀ : Data ι_p r_p} {x₁ : Data ι_c r_c}
    (hregs : ∀ c, x₀.regs (regMap c) = x₁.regs c)
    (hviews : ∀ i, (adapters i).view x₀ = x₁.addressSpaces i)
    (hinv : ∀ i, (adapters i).inv x₀) :
    AdapterRel adapters regMap x₀ x₁ x₀ :=
  ⟨hregs, hviews, hinv,
    ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ h => h, fun _ _ => rfl,
      fun _ _ _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## Adapter `CodeMacro` and structured/flat lowering -/

/-- `CodeMacro` lowering each callee port operation via `adapters`, forwarding scalar operations and
`rand` along `regMap`, and translating conditions directly via `Cond.rename regMap`. -/
@[expose] def adapterMacro {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p) :
    CodeMacro σ_c B r_c σ_p B r_p where
  fOp
    | .const d v => .op (.const (regMap d) v)
    | .copy d s => .op (.copy (regMap d) (regMap s))
    | .alu f d args => .op (.alu f (regMap d) (regMap ∘ args))
    | .load d t a => (adapters t).load (regMap d) (regMap a)
    | .store t ht a s => (adapters t).store ht (regMap a) (regMap s)
    | .grow d t ht => (adapters t).grow (regMap d) ht
    | .shrink t ht => (adapters t).shrink ht
    | .addressSpaceLen d t => (adapters t).addressSpaceLen (regMap d)
    | .addressSpaceWidth d t => (adapters t).addressSpaceWidth (regMap d)
  fRand d s := .rand (regMap d) (regMap s)
  fCond := .direct (Cond.rename regMap)

/-- `(adapterMacro adapters regMap).compileCode` preserves `¬ReadsWidth` when every adapter
satisfies `NotReadsWidth`. -/
theorem adapterMacro_compileCode_not_readsWidth {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    {adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p} (regMap : Fin r_c → Fin r_p)
    {code : Code σ_c B r_c} (had : ∀ i, (adapters i).NotReadsWidth) (hc : ¬code.ReadsWidth) :
    ¬((adapterMacro adapters regMap).compileCode code).ReadsWidth := by
  refine CodeMacro.compileCode_not_readsWidth (fun o ho => ?_) (fun d s => ?_) trivial hc
  · cases o with
    | const | copy => simp [adapterMacro, Op.ReadsWidth]
    | alu => simpa [adapterMacro, Op.ReadsWidth] using ho
    | load d t a => exact (had t).load (regMap d) (regMap a)
    | store t ht a s => exact (had t).store ht (regMap a) (regMap s)
    | grow d t ht => exact (had t).grow (regMap d) ht
    | shrink t ht => exact (had t).shrink ht
    | addressSpaceLen d t => exact (had t).addressSpaceLen (regMap d)
    | addressSpaceWidth d t => exact (had t).addressSpaceWidth (regMap d)
  · exact Code.readsWidth_rand (regMap d) (regMap s)

private def clearRegs {ι_p : Type*} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (regMap : Fin r_c → Fin r_p) : Program σ_p B r_p :=
  (List.finRange r_c).map fun i => .op (.const (regMap i) 0)

/-- Compile callee program `callee` for inline execution at `entryPc` in a caller program. Emits a
prologue clearing `regMap 0, ..., regMap (r_c - 1)` to `0`, lowers each instruction using
`(adapterMacro adapters regMap).compileProg` (relocating in-range jumps and branches via cumulative
instruction offsets and rewriting `Instr.halt` to jump to
`entryPc + (compileCall adapters regMap callee entryPc).length`), and appends a trailing self-loop
`.jump faultPc` one slot before the exit address so out-of-bounds targets, empty callees, and
fall-through past the final instruction diverge instead of entering the caller continuation. -/
def compileCall {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (callee : Program σ_c B r_c) (entryPc : ℕ) : Program σ_p B r_p :=
  let M := adapterMacro adapters regMap
  let bodyPc := entryPc + r_c
  let faultPc := bodyPc + (callee.map M.instrWidth).sum
  let exitPc := faultPc + 1
  clearRegs regMap ++ M.compileProg bodyPc exitPc callee ++ [.jump faultPc]

/-- Exact instruction count emitted by `compileCall`, matching the exit offset of
`compileCall_sound` and independent of `entryPc`. -/
theorem length_compileCall {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (callee : Program σ_c B r_c) (entryPc : ℕ) :
    (compileCall adapters regMap callee entryPc).length =
      r_c + (callee.map (adapterMacro adapters regMap).instrWidth).sum + 1 := by
  simp [compileCall, clearRegs, CodeMacro.length_compileProg, Nat.add_assoc]

/-! ## Adapter macro soundness and simulation certificates -/

private theorem canGrow_of_canShrink {m : AddressSpaceMode} (h : m.canShrink = true) :
    m.canGrow = true := by
  rcases m with _ | (_ | _) <;> simp_all [AddressSpaceMode.canGrow, AddressSpaceMode.canShrink]

section SimHelpers

variable {ι_c ι_p : Type*} [DecidableEq ι_p] {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p}
variable {B : Basis} {r_c r_p w : ℕ}
variable {adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p} {regMap : Fin r_c → Fin r_p}

private theorem callFrame_trans {x y z : Data ι_p r_p} (hv : AdaptersValid adapters regMap x.regs)
    (hxy : CallFrame adapters regMap x y) (hyz : CallFrame adapters regMap y z) :
    CallFrame adapters regMap x z := by
  refine ⟨fun r hr hs => (hyz.regs_eq r hr hs).trans (hxy.regs_eq r hr hs),
    fun t ht => (hyz.untouched_addressSpaces t ht).trans (hxy.untouched_addressSpaces t ht),
    fun t => (hyz.width_eq t).trans (hxy.width_eq t),
    fun t h => hyz.bounded t (hxy.bounded t h),
    fun t ht => (hyz.frontier_eq t ht).trans (hxy.frontier_eq t ht), fun t idx hi => ?_⟩
  refine (hyz.unowned_mem_eq t idx fun i hw ht hown => hi i hw ht ?_).trans
    (hxy.unowned_mem_eq t idx hi)
  exact ((adapters i).owns_congr (fun _ => hxy.param_regs_eq hv i) idx).mpr hown

private theorem callFrame_of_regs {x y : Data ι_p r_p}
    (hreg : ∀ r, r ∉ Set.range regMap → (∀ i, r ∉ (adapters i).scratch) → y.regs r = x.regs r)
    (hstore : y.addressSpaces = x.addressSpaces) : CallFrame adapters regMap x y :=
  ⟨hreg, fun _ _ => by rw [hstore], fun _ => by rw [hstore], fun _ h => hstore ▸ h,
    fun _ _ => by rw [hstore], fun _ _ _ => by rw [hstore]⟩

private theorem callFrame_of_mutates {i : ι_c} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    (hwi : (σ_c i).canWrite = true)
    (hres : (y.addressSpaces (adapters i).target).frontier ≠
      (x.addressSpaces (adapters i).target).frontier → (σ_c i).canGrow = true)
    (hallow : ∀ r ∈ allowed, r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch)
    (hmut : MutatesOnly (adapters i).target (adapters i).owns allowed x y) :
    CallFrame adapters regMap x y := by
  have onPort {P : Prop} (t : ι_p) (heq : t = (adapters i).target → P)
      (hne : y.addressSpaces t = x.addressSpaces t → P) : P :=
    (eq_or_ne t (adapters i).target).elim heq fun h => hne (hmut.other_addressSpaces t h)
  refine ⟨fun r hr hs => hmut.regs_eq r fun ha => (hallow r ha).elim hr (hs i),
    fun t ht => onPort t (fun h => absurd h.symm (ht i hwi)) id,
    fun t => onPort t (fun h => h ▸ hmut.width_eq) (congrArg _),
    fun t h => onPort t (fun h' => h' ▸ hmut.bounded (h' ▸ h)) (· ▸ h),
    fun t ht => onPort t (fun h => h ▸ by_contra fun hne =>
      Bool.false_ne_true ((ht i h.symm).1.symm.trans (hres hne))) (congrArg _),
    fun t idx hi => onPort t (fun h => h ▸ hmut.mem_eq idx (hi i hwi h.symm)) (· ▸ rfl)⟩

private theorem transport_valid {x y : Data ι_p r_p} (hv : AdaptersValid adapters regMap x.regs)
    (hframe : CallFrame adapters regMap x y) :
    AdaptersValid adapters regMap y.regs ∧
      ∀ i pk, (adapters i).headroom w x.regs pk → (adapters i).headroom w y.regs pk := by
  have hparam i r := hframe.param_regs_eq hv i (r := r)
  refine ⟨⟨hv.regMap_inj, hv.scratch_disjoint_regs, hv.param_disjoint_regs,
    hv.param_disjoint_scratch, fun i j hij hwi ht idx ⟨hi, hj⟩ =>
      hv.region_disjoint i j hij hwi ht idx
        ⟨((adapters i).owns_congr (hparam i) idx).mpr hi,
         ((adapters j).owns_congr (hparam j) idx).mpr hj⟩⟩,
    fun i pk => (adapters i).headroom_congr (hparam i)⟩

private theorem views_of_frame_addressSpaces {x y : Data ι_p r_p}
    (hv : AdaptersValid adapters regMap x.regs)
    (hfr : CallFrame adapters regMap x y) (hstore : y.addressSpaces = x.addressSpaces) (j : ι_c) :
    (adapters j).view y = (adapters j).view x ∧ ((adapters j).inv x → (adapters j).inv y) :=
  (adapters j).view_congr (fun _ => hfr.param_regs_eq hv j)
    (by rw [hstore]) (fun _ _ => by rw [hstore]) (fun hne => absurd (by rw [hstore]) hne)

private theorem other_adapter_preserved {i j : ι_c} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    (hij : j ≠ i) (hwi : (σ_c i).canWrite = true) (hv : AdaptersValid adapters regMap x.regs)
    (hallow : ∀ r ∈ allowed, r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch)
    (hmut : MutatesOnly (adapters i).target (adapters i).owns allowed x y) :
    (adapters j).view y = (adapters j).view x ∧ ((adapters j).inv x → (adapters j).inv y) := by
  have hparam : ∀ r ∈ (adapters j).paramRegs, y.regs r = x.regs r := fun r hr =>
    hmut.regs_eq r fun ha => (hallow r ha).elim
      (fun ⟨c, hc⟩ => hv.param_disjoint_regs j c (hc ▸ hr))
      (hv.param_disjoint_scratch j i hr)
  rcases eq_or_ne (adapters i).target (adapters j).target with ht | ht
  · refine (adapters j).view_congr hparam (ht ▸ hmut.width_eq)
      (fun idx hj => ?_) (fun hne idx hj => ?_)
    · rw [← ht]
      exact hmut.mem_eq idx fun hi => hv.region_disjoint i j hij.symm hwi ht idx ⟨hi, hj⟩
    · by_contra hlt
      have hge : min (x.addressSpaces (adapters i).target).frontier
          (y.addressSpaces (adapters i).target).frontier ≤ idx := by
        rw [ht]
        omega
      exact hv.region_disjoint i j hij.symm hwi ht idx
        ⟨hmut.frontier_suffix (ht ▸ hne) idx hge, hj⟩
  · have heq : y.addressSpaces (adapters j).target = x.addressSpaces (adapters j).target :=
      hmut.other_addressSpaces _ (Ne.symm ht)
    exact (adapters j).view_congr hparam (by rw [heq]) (fun _ _ => by rw [heq])
      (fun hne => absurd (by rw [heq]) hne)

private theorem adapterRel_set_reg {x₀ x₂ z : Data ι_p r_p} {x₁ : Data ι_c r_c}
    {scratch : Set (Fin r_p)} {d : Fin r_c} {v : ℕ}
    (hv₀ : AdaptersValid adapters regMap x₀.regs)
    (hrel : AdapterRel adapters regMap x₀ x₁ x₂)
    (hscrSub : ∀ r ∈ scratch, ∃ i, r ∈ (adapters i).scratch)
    (hd : z.regs (regMap d) = v) (hzt : z.addressSpaces = x₂.addressSpaces)
    (hkeep : ∀ r, r ≠ regMap d → r ∉ scratch → z.regs r = x₂.regs r) :
    AdapterRel adapters regMap x₀ (x₁.set d v) z := by
  have hv := (transport_valid (w := 0) hv₀ hrel.frame).1
  have hfr := callFrame_of_regs (adapters := adapters) (regMap := regMap)
    (fun r hr hs => hkeep r (fun h => hr ⟨d, h.symm⟩) fun h =>
      let ⟨i, hi⟩ := hscrSub r h
      hs i hi) hzt
  have hvi := views_of_frame_addressSpaces hv hfr hzt
  refine ⟨fun c => ?_, fun j => (hvi j).1.trans (hrel.views_eq j),
    fun j => (hvi j).2 (hrel.inv j), callFrame_trans hv₀ hrel.frame hfr,
    fun t ht => by rw [hzt, hrel.no_tail_frontier_eq t ht],
    fun {t i} ht hnt => by rw [hzt, (hvi i).1, hrel.frontier_delta ht hnt]⟩
  rcases eq_or_ne c d with rfl | hne
  · simpa [Data.set] using hd
  · rw [Data.set_regs, Function.update_of_ne hne, hkeep _ (hv₀.regMap_inj.ne hne) (fun h =>
      let ⟨i, hi⟩ := hscrSub _ h
      hv₀.scratch_disjoint_regs i c hi), hrel.regs_eq c]

private theorem lift_read {stepBound dilation : ℕ} {x₀ x₂ : Data ι_p r_p} {x₁ : Data ι_c r_c}
    {code : Code σ_p B r_p} {scratch : Set (Fin r_p)} {d : Fin r_c} {v : ℕ}
    (hsteps : stepBound ≤ dilation) (hv₀ : AdaptersValid adapters regMap x₀.regs)
    (hrel : AdapterRel adapters regMap x₀ x₁ x₂)
    (hscrSub : ∀ r ∈ scratch, ∃ i, r ∈ (adapters i).scratch)
    (hex : CodeExecPeak w code x₂ (fun y pk =>
      y.regs (regMap d) = v ∧ y.addressSpaces = x₂.addressSpaces ∧
        (∀ r, r ≠ regMap d → r ∉ scratch → y.regs r = x₂.regs r) ∧
        ∀ t, pk t = (x₂.addressSpaces t).frontier) stepBound) :
    CodeExecPeak w code x₂ (fun y pk =>
      AdapterRel adapters regMap x₀ (x₁.set d v) y ∧
        ∀ t, pk t ≤ max (x₂.addressSpaces t).frontier (y.addressSpaces t).frontier) dilation :=
  hex.mono (fun _ _ ⟨hd, hzt, hkeep, hpk⟩ =>
    ⟨adapterRel_set_reg hv₀ hrel hscrSub hd hzt hkeep,
      fun t => (hpk t).le.trans (le_max_left _ _)⟩) hsteps

private theorem lift_mut [DecidableEq ι_c] {dilation : ℕ} {x₀ x₂ : Data ι_p r_p}
    {x₁ y₁ : Data ι_c r_c} {code : Code σ_p B r_p} {i : ι_c}
    {dst : Option (Fin r_c × ℕ)} {t' : AddressSpace}
    (hwi : (σ_c i).canWrite = true)
    (hsteps : (adapters i).maxSteps ≤ dilation)
    (hv₀ : AdaptersValid adapters regMap x₀.regs)
    (hrel : AdapterRel adapters regMap x₀ x₁ x₂)
    (hy₁ : y₁ = dst.elim (x₁.setAddressSpace i t')
      (fun dv => (x₁.setAddressSpace i t').set dv.1 dv.2))
    (hex : CodeExecPeak w code x₂ (fun y pk =>
      (adapters i).view y = t' ∧ (adapters i).inv y ∧
        (∀ dv, dst = some dv → y.regs (regMap dv.1) = dv.2) ∧
        MutatesOnly (adapters i).target (adapters i).owns
          (dst.elim (adapters i).scratch (fun dv => {regMap dv.1} ∪ (adapters i).scratch)) x₂ y ∧
        (y.addressSpaces (adapters i).target).frontier + ((adapters i).view x₂).frontier =
          (x₂.addressSpaces (adapters i).target).frontier + t'.frontier ∧
        ((y.addressSpaces (adapters i).target).frontier ≠
          (x₂.addressSpaces (adapters i).target).frontier → (σ_c i).canGrow = true) ∧
        ∀ t, pk t ≤ max (x₂.addressSpaces t).frontier (y.addressSpaces t).frontier)
        (adapters i).maxSteps) :
    CodeExecPeak w code x₂ (fun y pk =>
      AdapterRel adapters regMap x₀ y₁ y ∧
        ∀ t, pk t ≤ max (x₂.addressSpaces t).frontier (y.addressSpaces t).frontier) dilation := by
  subst hy₁
  have hv := (transport_valid (w := 0) hv₀ hrel.frame).1
  have hallow : ∀ r ∈ dst.elim (adapters i).scratch
      (fun dv => {regMap dv.1} ∪ (adapters i).scratch),
      r ∈ Set.range regMap ∨ r ∈ (adapters i).scratch := fun _ =>
    match dst with
    | none => .inr
    | some dv => fun h => h.elim (fun he => .inl ⟨dv.1, he.symm⟩) .inr
  refine hex.mono (fun z _ ⟨hvi, hinvi, hdst, hmut, hdelta, hres, hpk⟩ => ⟨?_, hpk⟩) hsteps
  have hoth {j} (hij : j ≠ i) := other_adapter_preserved hij hwi hv hallow hmut
  have htail (hne : (z.addressSpaces (adapters i).target).frontier ≠
      (x₂.addressSpaces (adapters i).target).frontier) :
      ∃ N, ∀ idx, N ≤ idx → (adapters i).owns x₀.regs idx :=
    ⟨_, fun idx hidx => ((adapters i).owns_congr
      (fun _ => hrel.frame.param_regs_eq hv₀ i) idx).mpr (hmut.frontier_suffix hne idx hidx)⟩
  have hfrSame {t} (hno : (adapters i).target = t → (σ_c i).canGrow = true →
      ¬∃ N, ∀ idx, N ≤ idx → (adapters i).owns x₀.regs idx) :
      (z.addressSpaces t).frontier = (x₂.addressSpaces t).frontier := by
    rcases eq_or_ne t (adapters i).target with rfl | hne
    · exact by_contra fun h => hno rfl (hres h) (htail h)
    · exact congrArg AddressSpace.frontier (hmut.other_addressSpaces t hne)
  refine ⟨fun c => ?_, fun j => ?_,
    fun j => (eq_or_ne j i).elim (fun h => h ▸ hinvi) fun hij => (hoth hij).2 (hrel.inv j),
    callFrame_trans hv₀ hrel.frame (callFrame_of_mutates hwi hres hallow hmut),
    fun t hnt => (hfrSame (hnt i)).trans (hrel.no_tail_frontier_eq t hnt),
    fun {t j} htj hnt => ?_⟩
  · cases dst with
    | none => exact (hmut.regs_eq _ (hv₀.scratch_disjoint_regs i c)).trans (hrel.regs_eq c)
    | some dv =>
      rcases eq_or_ne c dv.1 with rfl | hne
      · simpa [Data.set] using hdst dv rfl
      · simp only [Option.elim_some, Data.set_regs, Function.update_of_ne hne, Data.setAddressSpace]
        exact (hmut.regs_eq _ fun h => h.elim (fun he => hne (hv₀.regMap_inj he))
          (hv₀.scratch_disjoint_regs i c)).trans (hrel.regs_eq c)
  · have has : (dst.elim (x₁.setAddressSpace i t')
        (fun dv => (x₁.setAddressSpace i t').set dv.1 dv.2)).addressSpaces =
        Function.update x₁.addressSpaces i t' := by
      cases dst <;> rfl
    rw [has]
    rcases eq_or_ne j i with rfl | hij
    · simpa using hvi
    · rw [Function.update_of_ne hij, (hoth hij).1, hrel.views_eq j]
  · have hprev := hrel.frontier_delta htj hnt
    rcases eq_or_ne j i with rfl | hji
    · rw [← htj] at hprev ⊢
      rw [hvi]
      omega
    · rw [hfrSame (hnt i hji.symm), (hoth hji).1, hprev]

private theorem adapterOp_sound [DecidableEq ι_c] {dilation : ℕ} {x₀ x₂ : Data ι_p r_p}
    {x₁ y₁ : Data ι_c r_c} {o : Op σ_c B r_c}
    (hdil : 1 ≤ dilation) (hsteps : ∀ i, (adapters i).maxSteps ≤ dilation)
    (hv₀ : AdaptersValid adapters regMap x₀.regs)
    (hrel : AdapterRel adapters regMap x₀ x₁ x₂)
    (heval : o.eval w x₁ = some y₁)
    (hhr : ∀ i, (adapters i).headroom w x₀.regs
      (max (x₁.addressSpaces i).frontier (y₁.addressSpaces i).frontier)) :
    CodeExecPeak w ((adapterMacro adapters regMap).fOp o) x₂ (fun y₂ pk =>
      AdapterRel adapters regMap x₀ y₁ y₂ ∧
        ∀ t, pk t ≤ max (x₂.addressSpaces t).frontier (y₂.addressSpaces t).frontier) dilation := by
  have htr := (transport_valid (w := w) hv₀ hrel.frame).2
  have hhrs i : (adapters i).headroom w x₂.regs ((adapters i).view x₂).frontier :=
    hrel.views_eq i ▸ htr i _ ((adapters i).headroom_mono (le_max_left _ _) (hhr i))
  have hsr := hv₀.scratch_disjoint_regs
  have hpr := hv₀.param_disjoint_regs
  have liftScalar {opP : Op σ_p B r_p} {d : Fin r_c} {v : ℕ}
      (hev : opP.eval w x₂ = some (x₂.set (regMap d) v)) (hy : y₁ = x₁.set d v) :
      CodeExecPeak w (.op opP) x₂ (fun y₂ pk =>
        AdapterRel adapters regMap x₀ y₁ y₂ ∧
          ∀ t, pk t ≤ max (x₂.addressSpaces t).frontier (y₂.addressSpaces t).frontier) dilation :=
    hy ▸ lift_read (scratch := ∅) hdil hv₀ hrel (fun _ => False.elim)
      (.op hev ⟨by simp [Data.set], rfl, fun _ hne _ => Function.update_of_ne hne _ _,
        fun _ => max_self _⟩)
  cases o with
  | const d v =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    exact liftScalar (by simp [Op.eval, Data.put, hf]) rfl
  | copy d src =>
    exact liftScalar (by simp [Op.eval, hrel.regs_eq]) (Option.some.inj heval).symm
  | alu f d args =>
    obtain ⟨v, ha, hp⟩ := Option.bind_eq_some_iff.mp heval
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hp
    exact liftScalar (by simp [Op.eval, show B.interp w f (x₂.regs ∘ regMap ∘ args) = some v by
      simpa [Function.comp_def, hrel.regs_eq] using ha, Data.put, hf]) rfl
  | load d i a =>
    obtain ⟨v, hr, hp⟩ := Option.bind_eq_some_iff.mp heval
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp hp
    exact lift_read (hsteps i) hv₀ hrel (fun _ h => ⟨i, h⟩)
      ((adapters i).load_spec (hsr i d) (hpr i d) (hsr i a) (hrel.inv i) (hhrs i)
        (by simpa [hrel.regs_eq, hrel.views_eq] using hr) hf)
  | addressSpaceLen d i =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    simpa only [adapterMacro, hrel.views_eq i] using
      lift_read (hsteps i) hv₀ hrel (fun _ h => ⟨i, h⟩)
        ((adapters i).addressSpaceLen_spec (hsr i d) (hpr i d) (hrel.inv i) (hhrs i)
          (hrel.views_eq i ▸ hf))
  | addressSpaceWidth d i =>
    obtain ⟨hf, rfl⟩ := Data.put_eq_some.mp heval
    simpa only [adapterMacro, hrel.views_eq i] using
      lift_read (hsteps i) hv₀ hrel (fun _ h => ⟨i, h⟩)
        ((adapters i).addressSpaceWidth_spec (hsr i d) (hpr i d) (hrel.inv i)
          (hrel.views_eq i ▸ hf))
  | store i ht a src =>
    obtain ⟨t', hw, rfl⟩ := Option.map_eq_some_iff.mp heval
    have hwf := congrArg AddressSpace.frontier (AddressSpace.write?_eq_some.mp hw).2.2.symm
    refine lift_mut (dst := none) ht (hsteps i) hv₀ hrel rfl
      (((adapters i).store_spec (hsr i a) (hsr i src) (hrel.inv i) (hhrs i)
        (by simpa [hrel.regs_eq, hrel.views_eq] using hw)).mono ?_ le_rfl)
    exact fun _ _ ⟨h1, h2, h3, hf, hpk⟩ => ⟨h1, h2, (fun _ h => nomatch h), h3,
      by rw [hf, hwf, hrel.views_eq i], fun h => (h hf).elim,
      fun t => (hpk t).le.trans (le_max_left _ _)⟩
  | grow d i ht =>
    obtain ⟨hfit, t', hp, rfl⟩ := Op.eval_grow_eq_some.mp heval
    obtain ⟨_, rfl⟩ := AddressSpace.push?_eq_some.mp hp
    have hvf := congrArg AddressSpace.frontier (hrel.views_eq i)
    have hhrg : (adapters i).headroom w x₂.regs (((adapters i).view x₂).frontier + 1) :=
      htr i _ (by simpa [Data.set, Data.setAddressSpace, hvf] using hhr i)
    refine lift_mut (dst := some (d, (x₁.addressSpaces i).frontier))
      (AddressSpaceMode.canWrite_of_canGrow ht) (hsteps i) hv₀ hrel rfl
      (((adapters i).grow_spec (ht := ht) (hsr i d) (hpr i d) (hrel.inv i)
        hhrg (hrel.views_eq i ▸ hfit)).mono ?_ le_rfl)
    refine fun _ _ ⟨hsp, hd, hinvi, hmut, hfr, hpk⟩ =>
      ⟨Option.some.inj ((hrel.views_eq i ▸ hsp).symm.trans hp), hinvi,
        fun _ h => Option.some.inj h ▸ hd.trans hvf, hmut, ?_,
        fun _ => ht, fun t => (hpk t).le.trans (le_max_right _ _)⟩
    dsimp only
    omega
  | shrink i ht =>
    obtain ⟨t', hp, rfl⟩ := Option.map_eq_some_iff.mp heval
    obtain ⟨hpos, htp⟩ := AddressSpace.pop?_eq_some.mp hp
    have hvf : t'.frontier + 1 = ((adapters i).view x₂).frontier :=
      hrel.views_eq i ▸ htp ▸ Nat.sub_add_cancel hpos
    refine lift_mut (dst := none) (AddressSpaceMode.canWrite_of_canShrink ht) (hsteps i) hv₀ hrel
      rfl (((adapters i).shrink_spec (hrel.inv i) (hhrs i) (hrel.views_eq i ▸ hp)).mono ?_ le_rfl)
    exact fun _ _ ⟨h1, h2, h3, hf, hpk⟩ => ⟨h1, h2, (fun _ h => nomatch h), h3, by omega,
      fun _ => canGrow_of_canShrink ht, fun t => (hpk t).le.trans (le_max_left _ _)⟩

private theorem clearList_detReach {pc : ℕ} (regMap : Fin r_c → Fin r_p)
    {caller : Program σ_p B r_p} {l : List (Fin r_c)} {x : Data ι_p r_p}
    (hp : Contains caller pc (l.map fun i => .op (.const (regMap i) 0))) :
    ∃ y : Data ι_p r_p,
      DetReach w caller (fun t => (x.addressSpaces t).frontier) ⟨pc, x⟩ ⟨pc + l.length, y⟩
        l.length ∧
      (∀ i ∈ l, y.regs (regMap i) = 0) ∧
      (∀ r, (∀ i ∈ l, r ≠ regMap i) → y.regs r = x.regs r) ∧
      y.addressSpaces = x.addressSpaces := by
  induction l generalizing pc x with
  | nil => exact ⟨x, .refl le_rfl, (fun _ h => nomatch h), fun _ _ => rfl, rfl⟩
  | cons a tl ih =>
    obtain ⟨y, hdr, hzero, hkeep, hstore⟩ := ih (x := x.set (regMap a) 0) hp.cons_tail
    have hst : step w caller ⟨pc, x⟩ = .next ⟨pc + 1, x.set (regMap a) 0⟩ := by
      simp [step, hp.head, Op.eval, Data.put, fits_zero w]
    refine ⟨y, ?_, fun i hi => ?_, fun r hr => ?_, hstore⟩
    · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
        DetReach.step (pk := fun t => (x.addressSpaces t).frontier) le_rfl hst hdr
    · rcases List.mem_cons.mp hi with rfl | htl
      · by_cases hex : ∃ j ∈ tl, regMap i = regMap j
        · obtain ⟨j, hj, heq⟩ := hex
          exact heq ▸ hzero j hj
        · simpa [Data.set] using hkeep (regMap i) fun j hj heq => hex ⟨j, hj, heq⟩
      · exact hzero i htl
    · rw [hkeep r fun i hi => hr i (List.mem_cons_of_mem a hi), Data.set_regs,
        Function.update_of_ne (hr a List.mem_cons_self)]

end SimHelpers

/-- `adapterMacro` lowers every `Instr.rand` to a single target `Instr.rand` of the same bound
within `dilation` total steps. -/
theorem adapterMacro_singleRand {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p w dilation : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    {x₀ : Data ι_p r_p} {peakMap : (ι_c → ℕ) → (ι_p → ℕ)}
    (hdil : 1 ≤ dilation) (hvalid : AdaptersValid adapters regMap x₀.regs)
    (hpm : ∀ {x₁ x₂}, AdapterRel adapters regMap x₀ x₁ x₂ →
      (fun t => (x₂.addressSpaces t).frontier) ≤
        peakMap (fun i => (x₁.addressSpaces i).frontier)) :
    (adapterMacro adapters regMap).SingleRand w w (AdapterRel adapters regMap x₀)
      (fun pk => ∀ i, (adapters i).headroom w x₀.regs (pk i)) peakMap dilation := by
  intro dst src x₁ x₂ p₂ pc₂ hrel hfit _ hp
  have hfr := hpm hrel
  refine ⟨⟨pc₂, x₂⟩, 0, regMap dst, regMap src, .refl hfr, hp.head, hrel.regs_eq src,
    (hrel.regs_eq src).symm ▸ hfit, fun j => ⟨x₂.set (regMap dst) j.val, 0, by omega, .refl hfr,
      adapterRel_set_reg (scratch := ∅) hvalid hrel (fun _ => False.elim)
        (by simp [Data.set]) rfl (fun _ hne _ => Function.update_of_ne hne _ _)⟩⟩

/-- Strict (`q = 0`) `CodeMacro.Sound` certificate for `adapterMacro` relative to entry state `x₀`,
parameterized by a caller-chosen monotone `peakMap` so concrete layouts stay computable and retain
tight target peak bounds. -/
@[expose] def adapterMacroSound {ι_c ι_p : Type*} [DecidableEq ι_c] [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    (x₀ : Data ι_p r_p) (w dilation : ℕ)
    (hdil : 1 ≤ dilation) (hsteps : ∀ i, (adapters i).maxSteps ≤ dilation)
    (hvalid : AdaptersValid adapters regMap x₀.regs)
    (peakMap : (ι_c → ℕ) → (ι_p → ℕ)) (hpm_mono : Monotone peakMap)
    (hpm : ∀ {x₁ x₂}, AdapterRel adapters regMap x₀ x₁ x₂ →
      (fun t => (x₂.addressSpaces t).frontier) ≤
        peakMap (fun i => (x₁.addressSpaces i).frontier)) :
    (adapterMacro adapters regMap).Sound w w where
  dataRel := AdapterRel adapters regMap x₀
  opOk _ := True
  randOk := True
  peakOk pk := ∀ i, (adapters i).headroom w x₀.regs (pk i)
  peakOk_anti hfg hg i := (adapters i).headroom_mono (hfg i) (hg i)
  peakMap := peakMap
  peakMap_mono := hpm_mono
  c := dilation
  c_pos := hdil
  q := 0
  q_lt_one := zero_lt_one
  frontier_le := hpm
  op_size_pos {o} _ := by
    cases o with
    | const | copy | alu => exact Nat.one_pos
    | load d t a => exact (adapters t).load_size_pos (regMap d) (regMap a)
    | store t ht a s => exact (adapters t).store_size_pos ht (regMap a) (regMap s)
    | grow d t ht => exact (adapters t).grow_size_pos (regMap d) ht
    | shrink t ht => exact (adapters t).shrink_size_pos ht
    | addressSpaceLen d t => exact (adapters t).addressSpaceLen_size_pos (regMap d)
    | addressSpaceWidth d t => exact (adapters t).addressSpaceWidth_size_pos (regMap d)
  op_sound _ hrel heval hok := by
    refine (adapterOp_sound hdil hsteps hvalid hrel heval hok).mono ?_ le_rfl
    intro y₂ pk ⟨hrel', hpk⟩
    refine ⟨hrel', fun t => (hpk t).trans (max_le ?_ ?_)⟩
    · exact (hpm hrel t).trans (hpm_mono le_sup_left t)
    · exact (hpm hrel' t).trans (hpm_mono le_sup_right t)
  rand_sound _ := fun hrel hfit hok hp =>
    CodeMacro.SingleRand.geomExec (M := adapterMacro adapters regMap)
      (dataRel := AdapterRel adapters regMap x₀)
      (peakOk := fun pk => ∀ i, (adapters i).headroom w x₀.regs (pk i))
      (peakMap := peakMap) (c := dilation)
      (adapterMacro_singleRand adapters regMap hdil hvalid hpm) hrel hfit hok hp
  condSound := .direct fun {cd _ x₂} hrel =>
    (Cond.holds_rename cd ⟨x₂.regs, fun _ => 0⟩).trans
      (iff_of_eq (congrArg (fun f => cd.Holds ⟨f, fun _ => 0⟩) (funext hrel.regs_eq)))

/-- **Subroutine call soundness.** If `caller` embeds `compileCall adapters regMap callee entryPc`
at `entryPc`, `adapters` and `regMap` satisfy `AdaptersValid`, each adapter starts satisfying `inv`,
and `callee` halts from zeroed registers and the initial adapter views with peaks
satisfying each adapter's `headroom`, then `caller` transitions cleanly from `entryPc` to
`entryPc + (compileCall adapters regMap callee entryPc).length` in at most
`r_c + dilation * bound` steps while preserving `inv`, `CallFrame`, and `CallPeak`. -/
theorem compileCall_sound {ι_c ι_p : Type*} [DecidableEq ι_c] [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p w entryPc bound
      contBound dilation : ℕ}
    (adapters : ∀ i, AddressSpaceAdapter σ_p (σ_c i) B r_p) (regMap : Fin r_c → Fin r_p)
    {callee : Program σ_c B r_c} {caller : Program σ_p B r_p}
    {x : Data ι_p r_p} {calleePost : AddressSpaceStore ι_c → (ι_c → ℕ) → Prop}
    {callerPost : AddressSpaceStore ι_p → (ι_p → ℕ) → Prop}
    (hdil : 1 ≤ dilation) (hsteps : ∀ i, (adapters i).maxSteps ≤ dilation)
    (hvalid : AdaptersValid adapters regMap x.regs) (hinv : ∀ i, (adapters i).inv x)
    (hcontProg : Cslib.Program.Contains caller entryPc (compileCall adapters regMap callee entryPc))
    (hcallee : HaltsPeak w callee (.init fun i => (adapters i).view x)
      (fun fin peak => calleePost fin peak ∧ ∀ i, (adapters i).headroom w x.regs (peak i)) bound)
    (hcont : ∀ y calleePeak callPeak,
      calleePost (fun i => (adapters i).view y) calleePeak →
      (∀ i, (adapters i).inv y) →
      CallFrame adapters regMap x y →
      CallPeak adapters x y calleePeak callPeak →
      HaltsPeak w caller ⟨entryPc + (compileCall adapters regMap callee entryPc).length, y⟩
        (fun fin contPeak => callerPost fin (fun t => max (callPeak t) (contPeak t))) contBound) :
    HaltsPeak w caller ⟨entryPc, x⟩ callerPost (r_c + dilation * bound + contBound) := by
  cases bound with
  | zero => cases hcallee
  | succ T =>
    classical
    let hasTail (t : ι_p) (i : ι_c) : Prop :=
      (adapters i).target = t ∧ (σ_c i).canGrow = true ∧
        ∃ N, ∀ idx, N ≤ idx → (adapters i).owns x.regs idx
    let peakMap (pk : ι_c → ℕ) (t : ι_p) : ℕ :=
      if h : ∃ i, hasTail t i then
        (x.addressSpaces t).frontier + (pk h.choose - ((adapters h.choose).view x).frontier)
      else (x.addressSpaces t).frontier
    have hpm_mono : Monotone peakMap := fun f g hfg t => by
      dsimp only [peakMap]
      split_ifs with h
      · exact Nat.add_le_add_left (Nat.sub_le_sub_right (hfg h.choose) _) _
      · exact le_rfl
    have hpm : ∀ {u₁ u₂}, AdapterRel adapters regMap x u₁ u₂ →
        (fun t => (u₂.addressSpaces t).frontier) ≤
          peakMap (fun i => (u₁.addressSpaces i).frontier) := fun {_ _} hr t => by
      dsimp only [peakMap]
      split_ifs with h
      · obtain ⟨hti, hgi, N₁, hN₁⟩ := h.choose_spec
        have hd := hr.frontier_delta hti fun j hji htj _ ⟨N₂, hN₂⟩ =>
          hvalid.region_disjoint h.choose j hji.symm (AddressSpaceMode.canWrite_of_canGrow hgi)
            (hti.trans htj.symm) (max N₁ N₂) ⟨hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩
        rw [hr.views_eq h.choose] at hd
        omega
      · exact (hr.no_tail_frontier_eq t fun i ht hg hn => h ⟨i, ht, hg, hn⟩).le
    obtain ⟨xMid, hdr, hzero, hkeep, hstore⟩ :=
      clearList_detReach (w := w) (l := List.finRange r_c) regMap hcontProg.append_left.append_left
    rw [List.length_finRange] at hdr
    have hfr := callFrame_of_regs (adapters := adapters) (regMap := regMap)
      (fun r hr _ => hkeep r fun i _ h => hr ⟨i, h.symm⟩) hstore
    have hvi := views_of_frame_addressSpaces hvalid hfr hstore
    have hcontBody : Contains caller (entryPc + r_c)
        ((adapterMacro adapters regMap).compileProg (entryPc + r_c)
          (entryPc + (compileCall adapters regMap callee entryPc).length) callee) := by
      simpa only [clearRegs, List.length_map, List.length_finRange, length_compileCall,
        Nat.add_assoc] using hcontProg.append_left.append_right
    let S := (adapterMacroSound adapters regMap x w dilation hdil hsteps hvalid peakMap
      hpm_mono hpm).toSubprogSimProg (basePc := entryPc + r_c) hcontBody
      (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    have hrelS : S.Rel (.init fun i => (adapters i).view x) ⟨entryPc + r_c, xMid⟩ :=
      ⟨rfl, fun c => hzero c (List.mem_finRange c), fun i => (hvi i).1, fun i => (hvi i).2 (hinv i),
        hfr, fun _ _ => by rw [hstore], fun {_ i} _ _ => by rw [hstore, (hvi i).1]⟩
    have hbody : HaltsPeak w caller ⟨entryPc + r_c, xMid⟩ callerPost
        (dilation * T + 1 + contBound) :=
      S.haltsPeak_cont hrelS hcallee (fun _ _ h => h.2)
        fun _ y₂ pk₁ pkSub ⟨hp₁, _⟩ hrel hs₂ hend hsub => by
          have hlo t : (x.addressSpaces t).frontier ≤ pkSub t := hstore ▸ hs₂ t
          refine hcont y₂ pk₁ pkSub (funext hrel.views_eq ▸ hp₁) hrel.inv hrel.frame
            ⟨fun t => ⟨hlo t, hend t⟩, fun t hng => le_antisymm ?_ (hlo t),
              fun {t i} ht huniq => ?_,
              fun ht huniq => hrel.frontier_delta ht fun j hji hjt hg =>
                absurd hg (by simp [(huniq j hji hjt).1])⟩
          · have hno : ¬∃ i, hasTail t i := fun ⟨i, ht, hg, _⟩ => by simp [hng i ht] at hg
            exact (hsub t).trans_eq (show peakMap pk₁ t = _ from dite_eq_right hno)
          · have hle : pkSub t ≤ peakMap pk₁ t := hsub t
            dsimp only [peakMap] at hle
            split_ifs at hle with h
            · have heq : h.choose = i := by_contra fun hne => by
                have ⟨htc, hgc, _⟩ := h.choose_spec
                simp [(huniq h.choose hne htc).1] at hgc
              exact heq ▸ hle
            · exact hle.trans (Nat.le_add_right _ _)
    obtain ⟨pkPre, _, _, hpreLe, hgo⟩ := hdr.haltsPeak
    refine (hgo hbody.le_peak).mono (fun _ _ ⟨q', ⟨hq', hqle⟩, heq⟩ => ?_) ?_
    · have hsup : pkPre ⊔ q' = q' :=
        sup_eq_right.mpr fun t => (hpreLe t).trans (hstore ▸ (hqle t).1)
      exact heq ▸ hsup.symm ▸ hq'
    · rw [Nat.mul_succ]
      omega

end Cslib.WordRAM.AddressSpace

end

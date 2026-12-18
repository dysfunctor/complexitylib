/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Assemble
public import CslibFrontier.Computability.WordRAM.AddressSpace.ExactAdditive
public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured

/-!
# Virtual address space adapters for subroutine calls

This module defines the per-port adapter interface `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter`
used by `Cslib.WordRAM.AddressSpace.compileCall` to bind callee address space ports to regions of
caller backing address spaces. Each adapter pairs structured `Cslib.WordRAM.AddressSpace.Code`
handlers for the six address space operations with a relational `AddressSpace` view of a single
backing address space `target`, an owned index predicate `owns`, a geometry invariant `inv`, a
downward-closed peak-frontier word-width guard `headroom`, and exact
`Cslib.WordRAM.AddressSpace.CodeExecPeak` simulation proofs recording per-address-space peak
frontiers.

Three built-in adapters are provided:

* `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.passthrough`: exposes a backing caller address
  space verbatim over any basis `B` with capability weakening along `≤` on `AddressSpaceMode`.
* `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.fixedSlice`: exposes a contiguous fixed slice
  `[regs base, regs base + regs len)` (permitting empty slices with `regs len = 0` and arbitrary
  `regs base`) over any basis simulating `Cslib.WordRAM.RegisterReduce.exactAdditive`, faulting via
  an unconditional out-of-bounds load when the callee index is at least `regs len` (or one step
  earlier at `.addressSpaceLen tmp target` when `¬ Fits w (x.addressSpaces target).frontier`).
* `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.tailSlice`: exposes a resizable suffix
  `[regs base, frontier)` over any basis simulating `Cslib.WordRAM.RegisterReduce.exactAdditive`,
  guarding `shrink` with `regs base < frontier` so a callee cannot shrink below `regs base`
  (faulting via an unconditional out-of-bounds load when empty, or one step earlier at
  `.addressSpaceLen tmp target` when `¬ Fits w (x.addressSpaces target).frontier`).

This module is original infrastructure and stays independent of
`Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.MutatesOnly`: single-operation frame contract on registers, untouched
  address spaces, cell widths, boundedness, unowned cells, and frontier-change suffixes.
* `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter`: virtual address space binding pairing
  positive-size `Code` handlers with view, owned region, geometry invariant, peak headroom, and
  local `CodeExecPeak` simulation proofs.
* `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.NotReadsWidth`: predicate asserting that none of
  an adapter's six handlers reads the CPU register width `w`.
* `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.passthrough`,
  `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.fixedSlice`,
  `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.tailSlice`: built-in verbatim, fixed-slice, and
  resizable-tail adapters.

## Main results

* `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.passthrough_notReadsWidth`,
  `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.fixedSlice_notReadsWidth`,
  `Cslib.WordRAM.AddressSpace.AddressSpaceAdapter.tailSlice_notReadsWidth`: none of the three
  built-in adapters reads the CPU register width `w`.
* `Cslib.WordRAM.AddressSpace.fixedSlice_load_oob`: loading at an index at or above `regs len`
  through `AddressSpaceAdapter.fixedSlice` faults in `step`.
* `Cslib.WordRAM.AddressSpace.tailSlice_shrink_underflow`: shrinking an
  `AddressSpaceAdapter.tailSlice` when `frontier ≤ regs base` faults in `step`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

open Cslib.WordRAM.RegisterReduce (exactAdditive not_readsWidth_exactAdditive)

/-! ## Adapter contract -/

/-- Single-operation caller-state frame recording that transitioning from `x` to `y` changes only
registers in `allowedRegs`, leaves address spaces other than `target` equal, preserves `target`'s
cell width and `AddressSpace.Bounded`, preserves cells outside `owns x.regs`, and shifts `target`'s
frontier only across a suffix owned by `owns x.regs`. -/
structure MutatesOnly {ι_p : Type*} {r_p : ℕ} (target : ι_p)
    (owns : (Fin r_p → ℕ) → ℕ → Prop) (allowedRegs : Set (Fin r_p))
    (x y : Data ι_p r_p) : Prop where
  /-- Registers outside `allowedRegs` keep their prior values. -/
  regs_eq : ∀ r, r ∉ allowedRegs → y.regs r = x.regs r
  /-- Caller address spaces distinct from `target` are unchanged. -/
  other_addressSpaces : ∀ t, t ≠ target → y.addressSpaces t = x.addressSpaces t
  /-- The backing address space retains its cell width. -/
  width_eq : (y.addressSpaces target).width = (x.addressSpaces target).width
  /-- The backing address space remains bounded when it starts bounded. -/
  bounded : (x.addressSpaces target).Bounded → (y.addressSpaces target).Bounded
  /-- Backing cells outside `owns x.regs` keep their values. -/
  mem_eq :
    ∀ idx, ¬ owns x.regs idx → (y.addressSpaces target).mem idx = (x.addressSpaces target).mem idx
  /-- Any change to `target`'s frontier lies within a suffix (`min ... ≤ idx`) contained in
  `owns x.regs`. -/
  frontier_suffix : (y.addressSpaces target).frontier ≠ (x.addressSpaces target).frontier →
    ∀ idx, min (x.addressSpaces target).frontier (y.addressSpaces target).frontier ≤ idx →
      owns x.regs idx

/-- A virtual address space adapter presenting a caller backing address space region as a single
callee port of mode `m` over caller signature `σ_p`, basis `B`, and `r_p` registers. -/
structure AddressSpaceAdapter {ι_p : Type*} [DecidableEq ι_p] (σ_p : AddressSpaceSig ι_p)
    (m : AddressSpaceMode) (B : Basis) (r_p : ℕ) where
  /-- Backing caller address space hosting this virtual port. -/
  target : ι_p
  /-- Caller scratch registers the emitted handlers may overwrite. -/
  scratch : Set (Fin r_p)
  /-- Caller parameter registers read by the adapter and held constant during a call. -/
  paramRegs : Set (Fin r_p)
  /-- Structured handler implementing `Op.load d port a`. -/
  load : Fin r_p → Fin r_p → Code σ_p B r_p
  /-- Structured handler implementing `Op.store port ht a s`. -/
  store : m.canWrite = true → Fin r_p → Fin r_p → Code σ_p B r_p
  /-- Structured handler implementing `Op.grow d port ht`. -/
  grow : Fin r_p → m.canGrow = true → Code σ_p B r_p
  /-- Structured handler implementing `Op.shrink port ht`. -/
  shrink : m.canShrink = true → Code σ_p B r_p
  /-- Structured handler implementing `Op.addressSpaceLen d port`. -/
  addressSpaceLen : Fin r_p → Code σ_p B r_p
  /-- Structured handler implementing `Op.addressSpaceWidth d port`. -/
  addressSpaceWidth : Fin r_p → Code σ_p B r_p
  /-- Every `load` handler assembles to at least one instruction. -/
  load_size_pos : ∀ d a, 0 < (load d a).size
  /-- Every `store` handler assembles to at least one instruction. -/
  store_size_pos : ∀ ht a s, 0 < (store ht a s).size
  /-- Every `grow` handler assembles to at least one instruction. -/
  grow_size_pos : ∀ d ht, 0 < (grow d ht).size
  /-- Every `shrink` handler assembles to at least one instruction. -/
  shrink_size_pos : ∀ ht, 0 < (shrink ht).size
  /-- Every `addressSpaceLen` handler assembles to at least one instruction. -/
  addressSpaceLen_size_pos : ∀ d, 0 < (addressSpaceLen d).size
  /-- Every `addressSpaceWidth` handler assembles to at least one instruction. -/
  addressSpaceWidth_size_pos : ∀ d, 0 < (addressSpaceWidth d).size
  /-- Upper bound on the flat steps taken by each succeeding handler invocation. -/
  maxSteps : ℕ
  /-- Abstract callee address space observed in caller machine state `x`. -/
  view : Data ι_p r_p → AddressSpace
  /-- Slice geometry invariant preserved across the call. -/
  inv : Data ι_p r_p → Prop
  /-- Backing index predicate characterizing cells on `target` owned by this view. -/
  owns : (Fin r_p → ℕ) → ℕ → Prop
  /-- Downward-closed CPU word-width headroom required for callee peak frontier `pk`. -/
  headroom : ℕ → (Fin r_p → ℕ) → ℕ → Prop
  /-- `headroom` is downward-closed in the callee peak frontier. -/
  headroom_mono : ∀ {w regs a b}, a ≤ b → headroom w regs b → headroom w regs a
  /-- `headroom` depends only on `paramRegs`. -/
  headroom_congr : ∀ {w pk regs₁ regs₂}, (∀ r ∈ paramRegs, regs₂ r = regs₁ r) →
    headroom w regs₁ pk → headroom w regs₂ pk
  /-- `owns` depends only on `paramRegs`. -/
  owns_congr : ∀ {regs₁ regs₂}, (∀ r ∈ paramRegs, regs₂ r = regs₁ r) →
    ∀ idx, owns regs₁ idx ↔ owns regs₂ idx
  /-- Preserving `paramRegs`, backing width, owned cells, and avoiding frontier shifts touching
  owned indices preserves both `view` and `inv`. -/
  view_congr : ∀ {x y : Data ι_p r_p},
    (∀ r ∈ paramRegs, y.regs r = x.regs r) →
    (y.addressSpaces target).width = (x.addressSpaces target).width →
    (∀ idx, owns x.regs idx → (y.addressSpaces target).mem idx = (x.addressSpaces target).mem idx) →
    ((y.addressSpaces target).frontier ≠ (x.addressSpaces target).frontier →
      ∀ idx, owns x.regs idx →
        idx < min (x.addressSpaces target).frontier (y.addressSpaces target).frontier) →
    view y = view x ∧ (inv x → inv y)
  /-- Soundness of `load` whenever the callee read succeeds and fits `w` bits. -/
  load_spec : ∀ {w d a v} {x : Data ι_p r_p},
    d ∉ scratch → d ∉ paramRegs → a ∉ scratch → inv x →
    headroom w x.regs (view x).frontier →
    (view x).read? (x.regs a) = some v → Fits w v →
    CodeExecPeak w (load d a) x
      (fun y pk => y.regs d = v ∧ y.addressSpaces = x.addressSpaces ∧
        (∀ r, r ≠ d → r ∉ scratch → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.addressSpaces t).frontier)
      maxSteps
  /-- Soundness of `store` whenever the callee write succeeds. -/
  store_spec : ∀ {w ht a s} {x : Data ι_p r_p} {t' : AddressSpace},
    a ∉ scratch → s ∉ scratch → inv x →
    headroom w x.regs (view x).frontier →
    (view x).write? (x.regs a) (x.regs s) = some t' →
    CodeExecPeak w (store ht a s) x
      (fun y pk => view y = t' ∧ inv y ∧ MutatesOnly target owns scratch x y ∧
        (y.addressSpaces target).frontier = (x.addressSpaces target).frontier ∧
        ∀ t, pk t = (x.addressSpaces t).frontier)
      maxSteps
  /-- Soundness of `grow` whenever the incremented callee frontier fits `w` bits and `headroom`. -/
  grow_spec : ∀ {w d ht} {x : Data ι_p r_p},
    d ∉ scratch → d ∉ paramRegs → inv x →
    headroom w x.regs ((view x).frontier + 1) → Fits w ((view x).frontier + 1) →
    CodeExecPeak w (grow d ht) x (fun y pk =>
      (view x).push? 0 = some (view y) ∧ y.regs d = (view x).frontier ∧
        inv y ∧ MutatesOnly target owns ({d} ∪ scratch) x y ∧
        (y.addressSpaces target).frontier = (x.addressSpaces target).frontier + 1 ∧
        ∀ t, pk t = (y.addressSpaces t).frontier)
      maxSteps
  /-- Soundness of `shrink` whenever the callee pop succeeds. -/
  shrink_spec : ∀ {w ht} {x : Data ι_p r_p} {t' : AddressSpace},
    inv x → headroom w x.regs (view x).frontier → (view x).pop? = some t' →
    CodeExecPeak w (shrink ht) x
      (fun y pk => view y = t' ∧ inv y ∧ MutatesOnly target owns scratch x y ∧
        (y.addressSpaces target).frontier + 1 = (x.addressSpaces target).frontier ∧
        ∀ t, pk t = (x.addressSpaces t).frontier)
      maxSteps
  /-- Soundness of `addressSpaceLen` whenever the virtual frontier fits `w` bits and `headroom`. -/
  addressSpaceLen_spec : ∀ {w d} {x : Data ι_p r_p},
    d ∉ scratch → d ∉ paramRegs → inv x →
    headroom w x.regs (view x).frontier → Fits w (view x).frontier →
    CodeExecPeak w (addressSpaceLen d) x (fun y pk =>
      y.regs d = (view x).frontier ∧ y.addressSpaces = x.addressSpaces ∧
        (∀ r, r ≠ d → r ∉ scratch → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.addressSpaces t).frontier)
      maxSteps
  /-- Soundness of `addressSpaceWidth` whenever the virtual cell width fits `w` bits. -/
  addressSpaceWidth_spec : ∀ {w d} {x : Data ι_p r_p},
    d ∉ scratch → d ∉ paramRegs → inv x → Fits w (view x).width →
    CodeExecPeak w (addressSpaceWidth d) x (fun y pk =>
      y.regs d = (view x).width ∧ y.addressSpaces = x.addressSpaces ∧
        (∀ r, r ≠ d → r ∉ scratch → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.addressSpaces t).frontier)
      maxSteps

/-- None of an adapter's six emitted handlers reads the CPU register width `w`. Keeping this
predicate separate from `AddressSpaceAdapter` lets custom adapters inspect `w`. The instruction
`Op.addressSpaceWidth` reads the backing address space's cell width rather than `w`. -/
structure AddressSpaceAdapter.NotReadsWidth {ι_p : Type*} [DecidableEq ι_p]
    {σ_p : AddressSpaceSig ι_p} {m : AddressSpaceMode} {B : Basis} {r_p : ℕ}
    (A : AddressSpaceAdapter σ_p m B r_p) : Prop where
  /-- No `load` handler reads the CPU register width. -/
  load : ∀ d a, ¬(A.load d a).ReadsWidth
  /-- No `store` handler reads the CPU register width. -/
  store : ∀ ht a s, ¬(A.store ht a s).ReadsWidth
  /-- No `grow` handler reads the CPU register width. -/
  grow : ∀ d ht, ¬(A.grow d ht).ReadsWidth
  /-- No `shrink` handler reads the CPU register width. -/
  shrink : ∀ ht, ¬(A.shrink ht).ReadsWidth
  /-- No `addressSpaceLen` handler reads the CPU register width. -/
  addressSpaceLen : ∀ d, ¬(A.addressSpaceLen d).ReadsWidth
  /-- No `addressSpaceWidth` handler reads the CPU register width. -/
  addressSpaceWidth : ∀ d, ¬(A.addressSpaceWidth d).ReadsWidth

private theorem slice_write? {bank bank' t' : AddressSpace} {base len i v : ℕ}
    (hw : bank.write? (base + i) v = some bank')
    (hsw : (bank.slice base len).write? i v = some t') :
    bank'.slice base len = t' := by
  obtain ⟨-, -, rfl⟩ := AddressSpace.write?_eq_some.mp hw
  obtain ⟨hi, -, rfl⟩ := AddressSpace.write?_eq_some.mp hsw
  dsimp only [AddressSpace.slice] at hi
  ext j
  · rfl
  · rfl
  · dsimp only [AddressSpace.slice]
    by_cases hj : j < len ∧ base + j < bank.frontier
    · rcases eq_or_ne j i with rfl | hne
      · simp [hj]
      · simp [hj, Function.update_of_ne (show base + j ≠ base + i by omega),
          Function.update_of_ne hne]
    · simp [hj, Function.update_of_ne (show j ≠ i by omega)]

private theorem slice_push? {bank bank' : AddressSpace} {base v : ℕ}
    (hbase : base ≤ bank.frontier) (hp : bank.push? v = some bank') :
    ∃ t', (bank.slice base (bank.frontier - base)).push? v = some t' ∧
      bank'.slice base (bank'.frontier - base) = t' := by
  obtain ⟨hv, rfl⟩ := AddressSpace.push?_eq_some.mp hp
  refine ⟨_, AddressSpace.push?_eq_some.mpr ⟨hv, rfl⟩, ?_⟩
  ext j
  · rfl
  · dsimp only [AddressSpace.slice]
    omega
  · dsimp only [AddressSpace.slice]
    rcases lt_trichotomy j (bank.frontier - base) with hlt | rfl | hgt
    · simp [show j < bank.frontier + 1 - base by omega, show base + j < bank.frontier + 1 by omega,
        hlt, show base + j < bank.frontier by omega, Nat.ne_of_lt hlt,
        show base + j ≠ bank.frontier by omega]
    · simp [show bank.frontier - base < bank.frontier + 1 - base by omega,
        show base + (bank.frontier - base) = bank.frontier by omega]
    · simp [show ¬ j < bank.frontier + 1 - base by omega, show ¬ j < bank.frontier - base by omega,
        Nat.ne_of_gt hgt]

private theorem slice_pop? {bank bank' t' : AddressSpace} {base : ℕ}
    (hbase : base < bank.frontier) (hp : bank.pop? = some bank')
    (hsp : (bank.slice base (bank.frontier - base)).pop? = some t') :
    bank'.slice base (bank'.frontier - base) = t' := by
  obtain ⟨-, rfl⟩ := AddressSpace.pop?_eq_some.mp hp
  obtain ⟨-, rfl⟩ := AddressSpace.pop?_eq_some.mp hsp
  ext j
  · rfl
  · dsimp only [AddressSpace.slice]
    omega
  · dsimp only [AddressSpace.slice]
    by_cases hlt : j < bank.frontier - base - 1
    · simp [show j < bank.frontier - 1 - base by omega, show base + j < bank.frontier - 1 by omega,
        show j < bank.frontier - base by omega, show base + j < bank.frontier by omega,
        show base + j ≠ bank.frontier - 1 by omega, show j ≠ bank.frontier - base - 1 by omega]
    · rcases eq_or_ne j (bank.frontier - base - 1) with rfl | hne
      · simp [show ¬ bank.frontier - base - 1 < bank.frontier - 1 - base by omega]
      · simp [show ¬ j < bank.frontier - 1 - base by omega,
          show ¬ j < bank.frontier - base by omega, hne]

local macro "oobFaultCode" tmp:term:arg target:term:arg : term =>
  `(.seq (.op (.addressSpaceLen $tmp $target)) (.op (.load $tmp $target $tmp)))

section Helpers

variable {ι_p : Type*} {r_p : ℕ}

private theorem eval_set_reg {x : Data ι_p r_p} {d : Fin r_p} {v : ℕ}
    {s : Set (Fin r_p)} :
    (x.set d v).regs d = v ∧ (x.set d v).addressSpaces = x.addressSpaces ∧
      (∀ r, r ≠ d → r ∉ s → (x.set d v).regs r = x.regs r) ∧
      ∀ t, max (x.addressSpaces t).frontier ((x.set d v).addressSpaces t).frontier =
        (x.addressSpaces t).frontier :=
  ⟨by simp [Data.set], rfl, fun _ hne _ => by simp [Data.set, Function.update_of_ne hne],
    fun _ => max_self _⟩

private theorem passthrough_view_congr {target : ι_p} {x y : Data ι_p r_p}
    (hw : (y.addressSpaces target).width = (x.addressSpaces target).width)
    (hmem : ∀ idx, True → (y.addressSpaces target).mem idx = (x.addressSpaces target).mem idx)
    (hfr : (y.addressSpaces target).frontier ≠ (x.addressSpaces target).frontier →
      ∀ idx, True → idx < min (x.addressSpaces target).frontier (y.addressSpaces target).frontier) :
    y.addressSpaces target = x.addressSpaces target ∧ (True → True) := by
  have hf : (y.addressSpaces target).frontier = (x.addressSpaces target).frontier := by
    by_contra hne
    have :=
      hfr hne (min (x.addressSpaces target).frontier (y.addressSpaces target).frontier) trivial
    omega
  refine ⟨?_, fun _ => trivial⟩
  ext i
  · exact hw
  · exact hf
  · exact hmem i trivial

private theorem fixedSlice_view_congr {target : ι_p} {base len : Fin r_p} {x y : Data ι_p r_p}
    (hr : ∀ r ∈ ({base, len} : Set (Fin r_p)), y.regs r = x.regs r)
    (hw : (y.addressSpaces target).width = (x.addressSpaces target).width)
    (hmem : ∀ idx, x.regs base ≤ idx ∧ idx < x.regs base + x.regs len →
      (y.addressSpaces target).mem idx = (x.addressSpaces target).mem idx)
    (hfr : (y.addressSpaces target).frontier ≠ (x.addressSpaces target).frontier →
      ∀ idx, x.regs base ≤ idx ∧ idx < x.regs base + x.regs len →
        idx < min (x.addressSpaces target).frontier (y.addressSpaces target).frontier) :
    (y.addressSpaces target).slice (y.regs base) (y.regs len) =
      (x.addressSpaces target).slice (x.regs base) (x.regs len) ∧
      ((x.regs len = 0 ∨ x.regs base + x.regs len ≤ (x.addressSpaces target).frontier) →
        y.regs len = 0 ∨ y.regs base + y.regs len ≤ (y.addressSpaces target).frontier) := by
  have hb := hr base (Set.mem_insert base {len})
  have hl := hr len (Set.mem_insert_of_mem base rfl)
  refine ⟨?_, fun hinv => ?_⟩
  · rcases eq_or_ne (x.regs len) 0 with h0 | hpos
    · ext i <;> simp [AddressSpace.slice, hw, hl, h0]
    · have hf : x.regs base + x.regs len ≤
          min (x.addressSpaces target).frontier (y.addressSpaces target).frontier ∨
          (y.addressSpaces target).frontier = (x.addressSpaces target).frontier := by
        by_cases heq : (y.addressSpaces target).frontier = (x.addressSpaces target).frontier
        · exact Or.inr heq
        · have := hfr heq (x.regs base + x.regs len - 1) ⟨by omega, by omega⟩
          exact Or.inl (by omega)
      ext i
      · exact hw
      · dsimp only [AddressSpace.slice]
        omega
      · simp only [AddressSpace.slice, hb, hl]
        have hiff : (i < x.regs len ∧ x.regs base + i < (y.addressSpaces target).frontier) ↔
            (i < x.regs len ∧ x.regs base + i < (x.addressSpaces target).frontier) := by omega
        by_cases hi : i < x.regs len ∧ x.regs base + i < (x.addressSpaces target).frontier
        · simp only [hi, hiff.mpr hi]
          exact hmem (x.regs base + i) ⟨by omega, by omega⟩
        · simp only [hi, mt hiff.mp hi, ↓reduceIte]
  · rcases eq_or_ne (x.regs len) 0 with h0 | hpos
    · exact Or.inl (hl.trans h0)
    · have hle := hinv.resolve_left hpos
      refine Or.inr ?_
      rw [hb, hl]
      by_cases hf : (y.addressSpaces target).frontier = (x.addressSpaces target).frontier
      · omega
      · have := hfr hf (x.regs base + x.regs len - 1) ⟨by omega, by omega⟩
        omega

private theorem tailSlice_view_congr {target : ι_p} {base : Fin r_p} {x y : Data ι_p r_p}
    (hr : ∀ r ∈ ({base} : Set (Fin r_p)), y.regs r = x.regs r)
    (hw : (y.addressSpaces target).width = (x.addressSpaces target).width)
    (hmem : ∀ idx, x.regs base ≤ idx →
      (y.addressSpaces target).mem idx = (x.addressSpaces target).mem idx)
    (hfr : (y.addressSpaces target).frontier ≠ (x.addressSpaces target).frontier →
      ∀ idx, x.regs base ≤ idx →
        idx < min (x.addressSpaces target).frontier (y.addressSpaces target).frontier) :
    (y.addressSpaces target).slice (y.regs base) ((y.addressSpaces target).frontier - y.regs base) =
      (x.addressSpaces target).slice (x.regs base)
        ((x.addressSpaces target).frontier - x.regs base) ∧
      (x.regs base ≤ (x.addressSpaces target).frontier →
        y.regs base ≤ (y.addressSpaces target).frontier) := by
  have hb := hr base rfl
  have hf : (y.addressSpaces target).frontier = (x.addressSpaces target).frontier := by
    by_contra hne
    have := hfr hne
      (max (x.regs base) (min (x.addressSpaces target).frontier (y.addressSpaces target).frontier))
      (le_max_left _ _)
    omega
  refine ⟨?_, fun hinv => by omega⟩
  ext i
  · exact hw
  · simp [AddressSpace.slice, hb, hf]
  · simp only [AddressSpace.slice, hb, hf]
    split
    · exact hmem (x.regs base + i) (by omega)
    · rfl

variable [DecidableEq ι_p] {σ_p : AddressSpaceSig ι_p} {B : Basis} {w : ℕ}

private theorem mutatesOnly_write {target : ι_p}
    {owns : (Fin r_p → ℕ) → ℕ → Prop} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    {bank' : AddressSpace} {idx v : ℕ}
    (hown : owns x.regs idx) (hw : (x.addressSpaces target).write? idx v = some bank')
    (hreg : ∀ r, r ∉ allowed → y.regs r = x.regs r)
    (hbank : y.addressSpaces = Function.update x.addressSpaces target bank') :
    MutatesOnly target owns allowed x y := by
  have hbd : (x.addressSpaces target).Bounded → (y.addressSpaces target).Bounded := fun hb => by
    simpa [hbank] using hb.write? hw
  obtain ⟨-, -, rfl⟩ := AddressSpace.write?_eq_some.mp hw
  refine ⟨hreg, fun t hne => by simp [hbank, Function.update_of_ne hne],
    by simp [hbank], hbd, fun j hj => ?_, fun hne => absurd (by simp [hbank]) hne⟩
  have hji : j ≠ idx := fun h => hj (h ▸ hown)
  simp [hbank, Function.update_of_ne hji]

private theorem mutatesOnly_push {target : ι_p}
    {owns : (Fin r_p → ℕ) → ℕ → Prop} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    {bank' : AddressSpace} {v : ℕ}
    (hsuf : ∀ idx, (x.addressSpaces target).frontier ≤ idx → owns x.regs idx)
    (hp : (x.addressSpaces target).push? v = some bank')
    (hreg : ∀ r, r ∉ allowed → y.regs r = x.regs r)
    (hbank : y.addressSpaces = Function.update x.addressSpaces target bank') :
    MutatesOnly target owns allowed x y := by
  have hbd : (x.addressSpaces target).Bounded → (y.addressSpaces target).Bounded := fun hb => by
    simpa [hbank] using hb.push? hp
  obtain ⟨-, rfl⟩ := AddressSpace.push?_eq_some.mp hp
  refine ⟨hreg, fun t hne => by simp [hbank, Function.update_of_ne hne],
    by simp [hbank], hbd, fun j hj => ?_, fun _ j hj => ?_⟩
  · have hne : j ≠ (x.addressSpaces target).frontier := fun h => hj (hsuf _ h.ge)
    simp [hbank, Function.update_of_ne hne]
  · simp only [hbank, Function.update_self] at hj
    exact hsuf j (by omega)

private theorem mutatesOnly_pop {target : ι_p}
    {owns : (Fin r_p → ℕ) → ℕ → Prop} {allowed : Set (Fin r_p)} {x y : Data ι_p r_p}
    {bank' : AddressSpace}
    (hsuf : ∀ idx, (x.addressSpaces target).frontier - 1 ≤ idx → owns x.regs idx)
    (hp : (x.addressSpaces target).pop? = some bank')
    (hreg : ∀ r, r ∉ allowed → y.regs r = x.regs r)
    (hbank : y.addressSpaces = Function.update x.addressSpaces target bank') :
    MutatesOnly target owns allowed x y := by
  have hbd : (x.addressSpaces target).Bounded → (y.addressSpaces target).Bounded := fun hb => by
    simpa [hbank] using hb.pop? hp
  obtain ⟨hpos, rfl⟩ := AddressSpace.pop?_eq_some.mp hp
  refine ⟨hreg, fun t hne => by simp [hbank, Function.update_of_ne hne],
    by simp [hbank], hbd, fun j hj => ?_, fun _ j hj => ?_⟩
  · have hne : j ≠ (x.addressSpaces target).frontier - 1 := fun h => hj (hsuf _ h.ge)
    simp [hbank, Function.update_of_ne hne]
  · simp only [hbank, Function.update_self] at hj
    exact hsuf j (by omega)

private theorem exec_two {o₁ o₂ : Op σ_p B r_p} {x y z : Data ι_p r_p}
    {post : Data ι_p r_p → Prop} (h₁ : o₁.eval w x = some y) (h₂ : o₂.eval w y = some z)
    (ht : y.addressSpaces = x.addressSpaces)
    (hz : ∀ t, (z.addressSpaces t).frontier ≤ (x.addressSpaces t).frontier) (hp : post z) :
    CodeExecPeak w (.seq (.op o₁) (.op o₂)) x
      (fun u pk => post u ∧ ∀ t, pk t = (x.addressSpaces t).frontier) 2 :=
  CodeExecPeak.seq (mid := fun y' pk => y' = y ∧ ∀ t, pk t = (x.addressSpaces t).frontier)
    (post := fun u pk => post u ∧ ∀ t, pk t = (x.addressSpaces t).frontier)
    (CodeExecPeak.op h₁ ⟨rfl, fun t => by simp [ht]⟩) fun _ _ ⟨hy, hpk⟩ => by
      subst hy
      exact CodeExecPeak.op h₂ ⟨hp, fun t => by simp [hpk t, ht, Nat.max_eq_left (hz t)]⟩

private theorem exec_slice_load {target : ι_p} (φ : exactAdditive.Simulates B)
    {base tmp d a : Fin r_p} {x : Data ι_p r_p} {len v : ℕ}
    (hlen : len = 0 ∨ x.regs base + len ≤ (x.addressSpaces target).frontier)
    (hbw : len = 0 ∨ x.regs base + len ≤ 2 ^ w)
    (hr : ((x.addressSpaces target).slice (x.regs base) len).read? (x.regs a) = some v)
    (hfit : Fits w v) :
    CodeExecPeak w (.seq (.op (exactAddOp φ tmp base a : Op σ_p B r_p))
      (.op (.load d target tmp))) x
      (fun y pk => y.regs d = v ∧ y.addressSpaces = x.addressSpaces ∧
        (∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 2 := by
  obtain ⟨hltA, rfl⟩ := AddressSpace.read?_eq_some.mp hr
  dsimp only [AddressSpace.slice] at hltA ⊢
  have hle := hlen.resolve_left (by omega)
  have hltW := hbw.resolve_left (by omega)
  have hcond : x.regs a < len ∧ x.regs base + x.regs a < (x.addressSpaces target).frontier := by
    omega
  have hr' : (x.addressSpaces target).read? (x.regs base + x.regs a) =
      some ((x.addressSpaces target).mem _) :=
    AddressSpace.read?_eq_some.mpr ⟨hcond.2, rfl⟩
  have hfit' : Fits w ((x.addressSpaces target).mem (x.regs base + x.regs a)) := by
    dsimp only [AddressSpace.slice] at hfit
    simpa [hcond] using hfit
  refine (exec_two
      (post := fun y => y.regs d = (x.addressSpaces target).mem (x.regs base + x.regs a) ∧
        y.addressSpaces = x.addressSpaces ∧
        ∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r)
    (eval_exactAddOp φ (show x.regs base + x.regs a < 2 ^ w by omega))
    (z := (x.set tmp (x.regs base + x.regs a)).set d
      ((x.addressSpaces target).mem (x.regs base + x.regs a)))
    (by simp [Op.eval, Data.set, hr', Data.put, hfit']) rfl (fun _ => le_rfl) ?_).mono
    (fun _ _ ⟨⟨h1, h2, h3⟩, hpk⟩ => ⟨by simpa [hcond] using h1, h2, h3, hpk⟩) le_rfl
  exact ⟨by simp [Data.set], rfl, fun r hrd hrt => by
    simp [Data.set, Function.update_of_ne hrd, Function.update_of_ne hrt]⟩

private theorem exec_slice_store {target : ι_p}
    (ht' : (σ_p target).canWrite = true) (φ : exactAdditive.Simulates B)
    {base tmp a s : Fin r_p} {owns : (Fin r_p → ℕ) → ℕ → Prop} {x : Data ι_p r_p}
    {len : ℕ} {t' : AddressSpace} (hs_s : s ≠ tmp) (hown : owns x.regs (x.regs base + x.regs a))
    (hlen : len = 0 ∨ x.regs base + len ≤ (x.addressSpaces target).frontier)
    (hbw : len = 0 ∨ x.regs base + len ≤ 2 ^ w)
    (hw : ((x.addressSpaces target).slice (x.regs base) len).write? (x.regs a) (x.regs s) =
      some t') :
    CodeExecPeak w (.seq (.op (exactAddOp φ tmp base a : Op σ_p B r_p))
      (.op (.store target ht' tmp s))) x
      (fun y pk => (∃ bank', y = (x.set tmp (x.regs base + x.regs a)).setAddressSpace target bank' ∧
        bank'.slice (x.regs base) len = t' ∧ bank'.frontier = (x.addressSpaces target).frontier ∧
        MutatesOnly target owns {tmp} x y) ∧ ∀ t, pk t = (x.addressSpaces t).frontier) 2 := by
  obtain ⟨hltA, hfv, -⟩ := AddressSpace.write?_eq_some.mp hw
  dsimp only [AddressSpace.slice] at hltA hfv
  have hle := hlen.resolve_left (by omega)
  have hltW := hbw.resolve_left (by omega)
  obtain ⟨bank', hw'⟩ : ∃ bank',
      (x.addressSpaces target).write? (x.regs base + x.regs a) (x.regs s) = some bank' :=
    ⟨_, AddressSpace.write?_eq_some.mpr ⟨by omega, hfv, rfl⟩⟩
  have hst := Function.update_of_ne hs_s (x.regs base + x.regs a) x.regs
  have hf' : bank'.frontier = (x.addressSpaces target).frontier :=
    (AddressSpace.write?_eq_some.mp hw').2.2 ▸ rfl
  exact exec_two (eval_exactAddOp φ (show x.regs base + x.regs a < 2 ^ w by omega))
    (z := (x.set tmp (x.regs base + x.regs a)).setAddressSpace target bank')
    (by simp [Op.eval, Data.set, hst, hw']) rfl
    (fun t => by by_cases ht : t = target <;> simp [Data.set, Data.setAddressSpace, ht, hf'])
    ⟨bank', rfl, slice_write? hw' hw, hf',
      mutatesOnly_write hown hw'
        (fun r hr => by simp [Data.set, Data.setAddressSpace, Function.update_of_ne hr]) rfl⟩

private theorem exec_addressSpaceWidth {target : ι_p} {d : Fin r_p} {s : Set (Fin r_p)}
    {x : Data ι_p r_p}
    {bound : ℕ} (hb : 1 ≤ bound) (hfit : Fits w (x.addressSpaces target).width) :
    CodeExecPeak w (.op (.addressSpaceWidth (σ := σ_p) (B := B) d target)) x
      (fun y pk => y.regs d = (x.addressSpaces target).width ∧ y.addressSpaces = x.addressSpaces ∧
        (∀ r, r ≠ d → r ∉ s → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) bound :=
  (CodeExecPeak.op (y := x.set d (x.addressSpaces target).width)
    (by simpa [Op.eval, Data.put] using hfit) eval_set_reg).mono (fun _ _ h => h) hb

private theorem passthrough_store_spec {target : ι_p}
    (hwrite : (σ_p target).canWrite = true) {a s : Fin r_p}
    {x : Data ι_p r_p} {t' : AddressSpace}
    (hw : (x.addressSpaces target).write? (x.regs a) (x.regs s) = some t') :
    CodeExecPeak w (.op (.store (σ := σ_p) (B := B) target hwrite a s)) x
      (fun y pk => y.addressSpaces target = t' ∧ True ∧
        MutatesOnly target (fun _ _ => True) ∅ x y ∧
        (y.addressSpaces target).frontier = (x.addressSpaces target).frontier ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 1 := by
  have hf : t'.frontier = (x.addressSpaces target).frontier :=
    (AddressSpace.write?_eq_some.mp hw).2.2 ▸ rfl
  exact .op (y := x.setAddressSpace target t') (by simp [Op.eval, hw])
    ⟨by simp [Data.setAddressSpace], trivial, mutatesOnly_write trivial hw (fun _ _ => rfl) rfl,
      by simp [Data.setAddressSpace, hf],
      fun t => by by_cases ht : t = target <;> simp [Data.setAddressSpace, ht, hf]⟩

private theorem passthrough_grow_spec {target : ι_p}
    {d : Fin r_p} (hgrow : (σ_p target).canGrow = true) {x : Data ι_p r_p}
    (hfit : Fits w ((x.addressSpaces target).frontier + 1)) :
    CodeExecPeak w (.op (.grow (σ := σ_p) (B := B) d target hgrow)) x
      (fun y pk => (x.addressSpaces target).push? 0 = some (y.addressSpaces target) ∧
        y.regs d = (x.addressSpaces target).frontier ∧ True ∧
        MutatesOnly target (fun _ _ => True) ({d} ∪ ∅) x y ∧
        (y.addressSpaces target).frontier = (x.addressSpaces target).frontier + 1 ∧
        ∀ t, pk t = (y.addressSpaces t).frontier) 1 := by
  refine (CodeExecPeak.op_grow hfit).mono ?_ le_rfl
  rintro _ _ ⟨rfl, hpk⟩
  have hp := (AddressSpace.push?_eq_some (t := x.addressSpaces target)).mpr ⟨fits_zero _, rfl⟩
  exact ⟨by simpa [Data.set, Data.setAddressSpace] using hp, by simp [Data.set], trivial,
    mutatesOnly_push (fun _ _ => trivial) hp
      (fun r hr => by
        simp [Data.set, Data.setAddressSpace,
          Function.update_of_ne (fun h => hr (Or.inl h))]) rfl,
    by simp [Data.set, Data.setAddressSpace], hpk⟩

private theorem passthrough_shrink_spec {target : ι_p}
    (hshrink : (σ_p target).canShrink = true) {x : Data ι_p r_p}
    {t' : AddressSpace} (hp : (x.addressSpaces target).pop? = some t') :
    CodeExecPeak w (.op (.shrink (σ := σ_p) (B := B) target hshrink)) x
      (fun y pk => y.addressSpaces target = t' ∧ True ∧
        MutatesOnly target (fun _ _ => True) ∅ x y ∧
        (y.addressSpaces target).frontier + 1 = (x.addressSpaces target).frontier ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 1 := by
  have hf : t'.frontier + 1 = (x.addressSpaces target).frontier := by
    obtain ⟨hpos, rfl⟩ := AddressSpace.pop?_eq_some.mp hp
    dsimp only
    omega
  exact .op (y := x.setAddressSpace target t') (by simp [Op.eval, hp])
    ⟨by simp [Data.setAddressSpace], trivial,
      mutatesOnly_pop (fun _ _ => trivial) hp (fun _ _ => rfl) rfl,
      by simp [Data.setAddressSpace, hf],
      fun t => by by_cases ht : t = target <;> simp [Data.setAddressSpace, ht, ← hf]⟩

private theorem fixedSlice_load_spec {target : ι_p} (φ : exactAdditive.Simulates B)
    {base len tmp d a : Fin r_p} {x : Data ι_p r_p} {v : ℕ}
    (hinv : x.regs len = 0 ∨ x.regs base + x.regs len ≤ (x.addressSpaces target).frontier)
    (hh : x.regs len = 0 ∨ x.regs base + x.regs len ≤ 2 ^ w)
    (hr : ((x.addressSpaces target).slice (x.regs base) (x.regs len)).read? (x.regs a) = some v)
    (hfit : Fits w v) :
    CodeExecPeak w (σ := σ_p)
      (.branch (.lt a len)
        (.seq (.op (exactAddOp φ tmp base a)) (.op (.load d target tmp)))
        (oobFaultCode tmp target)) x
      (fun y pk => y.regs d = v ∧ y.addressSpaces = x.addressSpaces ∧
        (∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 3 :=
  .branch_pos
    (by
      have hlt := (AddressSpace.read?_eq_some.mp hr).1
      dsimp only [AddressSpace.slice] at hlt
      simpa [Cond.holds_eq] using Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _))
    (exec_slice_load φ hinv hh hr hfit)

private theorem fixedSlice_store_spec {target : ι_p}
    (φ : exactAdditive.Simulates B) {base len tmp a s : Fin r_p} (hbt : base ≠ tmp)
    (hlt : len ≠ tmp)
    (hwrite : (σ_p target).canWrite = true) {x : Data ι_p r_p}
    {t' : AddressSpace} (hs_s : s ∉ ({tmp} : Set (Fin r_p)))
    (hinv : x.regs len = 0 ∨ x.regs base + x.regs len ≤ (x.addressSpaces target).frontier)
    (hh : x.regs len = 0 ∨ x.regs base + x.regs len ≤ 2 ^ w)
    (hw : ((x.addressSpaces target).slice (x.regs base) (x.regs len)).write? (x.regs a) (x.regs s) =
      some t') :
    CodeExecPeak w (σ := σ_p)
      (.branch (.lt a len)
        (.seq (.op (exactAddOp φ tmp base a)) (.op (.store target hwrite tmp s)))
        (oobFaultCode tmp target)) x
      (fun y pk => (y.addressSpaces target).slice (y.regs base) (y.regs len) = t' ∧
        (y.regs len = 0 ∨ y.regs base + y.regs len ≤ (y.addressSpaces target).frontier) ∧
        MutatesOnly target (fun regs idx => regs base ≤ idx ∧ idx < regs base + regs len)
          {tmp} x y ∧
        (y.addressSpaces target).frontier = (x.addressSpaces target).frontier ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 3 := by
  have hltA : x.regs a < x.regs len :=
    Nat.lt_of_lt_of_le (AddressSpace.write?_eq_some.mp hw).1 (Nat.min_le_left _ _)
  have hle := hinv.resolve_left (by omega)
  have hbt' := Function.update_of_ne hbt (x.regs base + x.regs a) x.regs
  have hlt' := Function.update_of_ne hlt (x.regs base + x.regs a) x.regs
  exact .branch_pos (by simpa [Cond.holds_eq] using hltA)
    ((exec_slice_store (owns := fun regs idx => regs base ≤ idx ∧ idx < regs base + regs len)
      hwrite φ hs_s ⟨by omega, by omega⟩ hinv hh hw).mono
      (fun _ _ ⟨⟨bank', hy, hsub, hf', hmut⟩, hpk⟩ => by
        subst hy
        exact ⟨by simpa [Data.set, Data.setAddressSpace, hbt', hlt'] using hsub,
          Or.inr (by simp [Data.set, Data.setAddressSpace, hbt', hlt', hf', hle]), hmut,
          by simp [Data.set, Data.setAddressSpace, hf'], hpk⟩) le_rfl)

private theorem tailSlice_load_spec {target : ι_p} (φ : exactAdditive.Simulates B)
    {base tmp d a : Fin r_p} {x : Data ι_p r_p} {v : ℕ}
    (hinv : x.regs base ≤ (x.addressSpaces target).frontier)
    (hh : Fits w (x.regs base + ((x.addressSpaces target).frontier - x.regs base)))
    (hr : ((x.addressSpaces target).slice (x.regs base)
      ((x.addressSpaces target).frontier - x.regs base)).read? (x.regs a) = some v)
    (hfit : Fits w v) :
    CodeExecPeak w (σ := σ_p)
      (.seq (.op (exactAddOp φ tmp base a)) (.op (.load d target tmp))) x
      (fun y pk => y.regs d = v ∧ y.addressSpaces = x.addressSpaces ∧
        (∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 3 := by
  dsimp only [Fits] at hh
  exact (exec_slice_load φ (Or.inr (by omega)) (Or.inr (by omega)) hr hfit).mono
    (fun _ _ h => h) (by omega)

private theorem tailSlice_store_spec {target : ι_p}
    (φ : exactAdditive.Simulates B) {base tmp a s : Fin r_p} (hbt : base ≠ tmp)
    (hwrite : (σ_p target).canWrite = true) {x : Data ι_p r_p} {t' : AddressSpace}
    (hs_s : s ∉ ({tmp} : Set (Fin r_p)))
    (hinv : x.regs base ≤ (x.addressSpaces target).frontier)
    (hh : Fits w (x.regs base + ((x.addressSpaces target).frontier - x.regs base)))
    (hw : ((x.addressSpaces target).slice (x.regs base)
      ((x.addressSpaces target).frontier - x.regs base)).write? (x.regs a) (x.regs s) = some t') :
    CodeExecPeak w (σ := σ_p)
      (.seq (.op (exactAddOp φ tmp base a)) (.op (.store target hwrite tmp s))) x
      (fun y pk => (y.addressSpaces target).slice (y.regs base)
          ((y.addressSpaces target).frontier - y.regs base) = t' ∧
        y.regs base ≤ (y.addressSpaces target).frontier ∧
        MutatesOnly target (fun regs idx => regs base ≤ idx) {tmp} x y ∧
        (y.addressSpaces target).frontier = (x.addressSpaces target).frontier ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 3 := by
  dsimp only [Fits] at hh
  have hbt' := Function.update_of_ne hbt (x.regs base + x.regs a) x.regs
  exact (exec_slice_store (owns := fun regs idx => regs base ≤ idx)
    hwrite φ hs_s (by omega) (Or.inr (by omega)) (Or.inr (by omega)) hw).mono
    (fun _ _ ⟨⟨bank', hy, hsub, hf', hmut⟩, hpk⟩ => by
      subst hy
      exact ⟨by simpa [Data.set, Data.setAddressSpace, hbt', hf'] using hsub,
        by simp [Data.set, Data.setAddressSpace, hbt', hf', hinv], hmut,
        by simp [Data.set, Data.setAddressSpace, hf'], hpk⟩) (by omega)

private theorem tailSlice_grow_spec {target : ι_p}
    (φ : exactAdditive.Simulates B) {base tmp d : Fin r_p}
    (hgrow : (σ_p target).canGrow = true) {x : Data ι_p r_p}
    (hd_p : d ∉ ({base} : Set (Fin r_p))) (hinv : x.regs base ≤ (x.addressSpaces target).frontier)
    (hh : Fits w (x.regs base + ((x.addressSpaces target).frontier - x.regs base + 1))) :
    CodeExecPeak w (σ := σ_p)
      (.seq (.op (.grow d target hgrow)) (.op (exactSubOp φ d d base))) x
      (fun y pk =>
        ((x.addressSpaces target).slice (x.regs base)
          ((x.addressSpaces target).frontier - x.regs base)).push? 0 =
          some ((y.addressSpaces target).slice (y.regs base)
            ((y.addressSpaces target).frontier - y.regs base)) ∧
        y.regs d = (x.addressSpaces target).frontier - x.regs base ∧
        y.regs base ≤ (y.addressSpaces target).frontier ∧
        MutatesOnly target (fun regs idx => regs base ≤ idx) ({d} ∪ {tmp}) x y ∧
        (y.addressSpaces target).frontier = (x.addressSpaces target).frontier + 1 ∧
        ∀ t, pk t = (y.addressSpaces t).frontier) 3 := by
  dsimp only [Fits] at hh
  have hfitF : Fits w ((x.addressSpaces target).frontier + 1) := Nat.lt_of_le_of_lt (by omega) hh
  have hbd : base ≠ d := fun h => hd_p (h ▸ rfl)
  refine ((CodeExecPeak.op_grow hfitF).seq (n₂ := 1) ?_).mono (fun _ _ h => h) (by omega)
  rintro x1 _ ⟨hx1, hpk₁⟩
  have hp := (AddressSpace.push?_eq_some (t := x.addressSpaces target)).mpr ⟨fits_zero _, rfl⟩
  obtain ⟨t', hsp, hview⟩ := slice_push? hinv hp
  have hbd1 : x1.regs base = x.regs base := by simp [hx1, Data.set, Data.setAddressSpace, hbd]
  have hd1 : x1.regs d = (x.addressSpaces target).frontier := by simp [hx1, Data.set]
  have hsub := eval_exactSubOp (σ := σ_p) (w := w) φ (d := d) (a := d) (b := base) (x := x1)
    (by omega) (show x1.regs d - x1.regs base < 2 ^ w by omega)
  rw [hd1, hbd1] at hsub
  have hbd2 : (x1.set d ((x.addressSpaces target).frontier - x.regs base)).regs base =
      x.regs base := by
    simp [Data.set, Function.update_of_ne hbd, hbd1]
  have ht2 : (x1.set d ((x.addressSpaces target).frontier - x.regs base)).addressSpaces target =
      ⟨(x.addressSpaces target).width, (x.addressSpaces target).frontier + 1,
        Function.update (x.addressSpaces target).mem (x.addressSpaces target).frontier 0⟩ := by
    simp [Data.set, hx1, Data.setAddressSpace]
  exact CodeExecPeak.op hsub ⟨by rwa [hbd2, ht2, hview], by simp [Data.set],
    by simpa [hbd2, ht2] using Nat.le_succ_of_le hinv,
    mutatesOnly_push (fun _ hi => by omega) hp
      (fun r hr => by
        simp [Data.set, hx1, Data.setAddressSpace,
          Function.update_of_ne (fun h => hr (Or.inl h))]) (hx1 ▸ rfl),
    by rw [ht2], fun t => by simp [hpk₁ t, Data.set]⟩

private theorem tailSlice_shrink_spec {target : ι_p}
    {base tmp : Fin r_p} (hbt : base ≠ tmp)
    (hshrink : (σ_p target).canShrink = true)
    {x : Data ι_p r_p} {t' : AddressSpace} (hinv : x.regs base ≤ (x.addressSpaces target).frontier)
    (hh : Fits w (x.regs base + ((x.addressSpaces target).frontier - x.regs base)))
    (hp : ((x.addressSpaces target).slice (x.regs base)
      ((x.addressSpaces target).frontier - x.regs base)).pop? = some t') :
    CodeExecPeak w (σ := σ_p) (B := B)
      (.seq (.op (.addressSpaceLen tmp target))
        (.branch (.lt base tmp) (.op (.shrink target hshrink))
          (.op (.load tmp target tmp)))) x
      (fun y pk => (y.addressSpaces target).slice (y.regs base)
          ((y.addressSpaces target).frontier - y.regs base) = t' ∧
        y.regs base ≤ (y.addressSpaces target).frontier ∧
        MutatesOnly target (fun regs idx => regs base ≤ idx) {tmp} x y ∧
        (y.addressSpaces target).frontier + 1 = (x.addressSpaces target).frontier ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 3 := by
  obtain ⟨hpos, -⟩ := AddressSpace.pop?_eq_some.mp hp
  dsimp only [AddressSpace.slice, Fits] at hpos hh
  have hfitF : Fits w (x.addressSpaces target).frontier := Nat.lt_of_le_of_lt (by omega) hh
  have hbt' := Function.update_of_ne hbt (x.addressSpaces target).frontier x.regs
  obtain ⟨bank', hp'⟩ : ∃ bank', (x.addressSpaces target).pop? = some bank' :=
    ⟨_, AddressSpace.pop?_eq_some.mpr ⟨by omega, rfl⟩⟩
  have hf' : bank'.frontier + 1 = (x.addressSpaces target).frontier := by
    obtain ⟨-, rfl⟩ := AddressSpace.pop?_eq_some.mp hp'
    dsimp only
    omega
  have hlenEv : (Op.addressSpaceLen (σ := σ_p) (B := B) tmp target).eval w x =
      some (x.set tmp (x.addressSpaces target).frontier) := Data.put_eq_some.mpr ⟨hfitF, rfl⟩
  refine CodeExecPeak.seq (n₁ := 1) (n₂ := 2)
    (mid := fun y pk => y = x.set tmp (x.addressSpaces target).frontier ∧
      ∀ t, pk t = (x.addressSpaces t).frontier)
    (CodeExecPeak.op hlenEv ⟨rfl, fun _ => max_self _⟩) fun _ _ ⟨hy, hpk₁⟩ => ?_
  subst hy
  have hltBT : (x.set tmp (x.addressSpaces target).frontier).regs base <
      (x.set tmp (x.addressSpaces target).frontier).regs tmp := by
    simp only [Data.set, hbt', Function.update_self]
    omega
  have hinv2 : x.regs base ≤ bank'.frontier := by omega
  exact .branch_pos (by simpa [Cond.holds_eq] using hltBT)
    (CodeExecPeak.op
      (y := (x.set tmp (x.addressSpaces target).frontier).setAddressSpace target bank')
      (by simp [Op.eval, Data.set, hp'])
      ⟨by simpa [Data.set, Data.setAddressSpace, hbt'] using slice_pop? (by omega) hp' hp,
        by simpa [Data.set, Data.setAddressSpace, hbt'] using hinv2,
        mutatesOnly_pop (fun _ hi => by omega) hp'
          (fun r hr => by simp [Data.set, Data.setAddressSpace, Function.update_of_ne hr]) rfl,
        by simp [Data.set, Data.setAddressSpace, hf'],
        fun t => by
          by_cases ht : t = target <;> simp [ht, hpk₁, Data.set, Data.setAddressSpace, ← hf']⟩)

private theorem tailSlice_addressSpaceLen_spec {target : ι_p} (φ : exactAdditive.Simulates B)
    {base tmp d : Fin r_p} {x : Data ι_p r_p} (hd_p : d ∉ ({base} : Set (Fin r_p)))
    (hinv : x.regs base ≤ (x.addressSpaces target).frontier)
    (hh : Fits w (x.regs base + ((x.addressSpaces target).frontier - x.regs base))) :
    CodeExecPeak w (σ := σ_p)
      (.seq (.op (.addressSpaceLen d target)) (.op (exactSubOp φ d d base))) x
      (fun y pk => y.regs d = (x.addressSpaces target).frontier - x.regs base ∧
        y.addressSpaces = x.addressSpaces ∧
        (∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r) ∧
        ∀ t, pk t = (x.addressSpaces t).frontier) 3 := by
  dsimp only [Fits] at hh
  have hfitF : Fits w (x.addressSpaces target).frontier := Nat.lt_of_le_of_lt (by omega) hh
  have hbd : base ≠ d := fun h => hd_p (h ▸ rfl)
  let x1 := x.set d (x.addressSpaces target).frontier
  have hd1 : x1.regs d = (x.addressSpaces target).frontier := by simp [x1, Data.set]
  have hbd1 : x1.regs base = x.regs base := by simp [x1, Data.set, hbd]
  have hsub := eval_exactSubOp (σ := σ_p) (w := w) φ (d := d) (a := d) (b := base) (x := x1)
    (by omega) (show x1.regs d - x1.regs base < 2 ^ w by omega)
  rw [hd1, hbd1] at hsub
  have hlenEv : (Op.addressSpaceLen (σ := σ_p) (B := B) d target).eval w x = some x1 :=
    Data.put_eq_some.mpr ⟨hfitF, rfl⟩
  refine (exec_two (post := fun y => y.regs d = (x.addressSpaces target).frontier - x.regs base ∧
      y.addressSpaces = x.addressSpaces ∧
      ∀ r, r ≠ d → r ∉ ({tmp} : Set (Fin r_p)) → y.regs r = x.regs r)
    hlenEv hsub rfl (fun _ => le_rfl) ?_).mono
    (fun _ _ ⟨⟨h1, h2, h3⟩, hpk⟩ => ⟨h1, h2, h3, hpk⟩) (by omega)
  exact ⟨by simp [Data.set], rfl, fun r hrd _ => by
    simp [Data.set, x1, Function.update_of_ne hrd]⟩

end Helpers

/-! ## Built-in adapters -/

namespace AddressSpaceAdapter

/-- Verbatim adapter binding a callee port of mode `m` directly to caller address space `target`
with capability weakening `hcompat`. Works over any operation basis `B` with step dilation `1`. -/
@[expose] def passthrough {ι_p : Type*} [DecidableEq ι_p] {σ_p : AddressSpaceSig ι_p}
    (target : ι_p) (m : AddressSpaceMode) (hcompat : m ≤ σ_p target) (B : Basis) (r_p : ℕ) :
    AddressSpaceAdapter σ_p m B r_p where
  target := target
  scratch := ∅
  paramRegs := ∅
  load d a := .op (.load d target a)
  store ht a s :=
    let ⟨hwrite, _, _⟩ := hcompat
    .op (.store target (hwrite ht) a s)
  grow d ht :=
    let ⟨_, hgrow, _⟩ := hcompat
    .op (.grow d target (hgrow ht))
  shrink ht :=
    let ⟨_, _, hshrink⟩ := hcompat
    .op (.shrink target (hshrink ht))
  addressSpaceLen d := .op (.addressSpaceLen d target)
  addressSpaceWidth d := .op (.addressSpaceWidth d target)
  load_size_pos _ _ := Nat.one_pos
  store_size_pos _ _ _ := Nat.one_pos
  grow_size_pos _ _ := Nat.one_pos
  shrink_size_pos _ := Nat.one_pos
  addressSpaceLen_size_pos _ := Nat.one_pos
  addressSpaceWidth_size_pos _ := Nat.one_pos
  maxSteps := 1
  view x := x.addressSpaces target
  inv _ := True
  owns _ _ := True
  headroom _ _ _ := True
  headroom_mono _ _ := trivial
  headroom_congr _ _ := trivial
  owns_congr _ _ := Iff.rfl
  view_congr _ := by exact passthrough_view_congr
  load_spec _ _ _ _ _ hr hfit := by
    exact .op (Option.bind_eq_some_iff.mpr ⟨_, hr, Data.put_eq_some.mpr ⟨hfit, rfl⟩⟩) eval_set_reg
  store_spec _ _ _ _ := by exact passthrough_store_spec _
  grow_spec _ _ _ _ := by exact passthrough_grow_spec _
  shrink_spec _ _ := by exact passthrough_shrink_spec _
  addressSpaceLen_spec _ _ _ _ hfit := by exact .op (Data.put_eq_some.mpr ⟨hfit, rfl⟩) eval_set_reg
  addressSpaceWidth_spec _ _ _ := by exact exec_addressSpaceWidth le_rfl

/-- Fixed contiguous slice adapter exposing `[regs base, regs base + regs len)` inside caller
address space `target` with capability mode `m ≤ .readWrite .fixed`; empty slices (`regs len = 0`)
are permitted with arbitrary `regs base`. Accessing an index `a ≥ regs len` branches to
`.addressSpaceLen tmp target` followed by an unconditional out-of-bounds read on `target`, faulting
in `step` (one step earlier at `.addressSpaceLen tmp target` when
`¬ Fits w (x.addressSpaces target).frontier`). -/
@[expose] def fixedSlice {ι_p : Type*} [DecidableEq ι_p] {σ_p : AddressSpaceSig ι_p} {B : Basis}
    {r_p : ℕ} (target : ι_p) (m : AddressSpaceMode) (hm : m ≤ .readWrite .fixed)
    (hcompat : m ≤ σ_p target)
    (φ : exactAdditive.Simulates B) (base len tmp : Fin r_p) (hbt : base ≠ tmp) (hlt : len ≠ tmp) :
    AddressSpaceAdapter σ_p m B r_p where
  target := target
  scratch := {tmp}
  paramRegs := {base, len}
  load d a :=
    .branch (.lt a len)
      (.seq (.op (exactAddOp φ tmp base a)) (.op (.load d target tmp)))
      (oobFaultCode tmp target)
  store ht a s :=
    let ⟨hwrite, _, _⟩ := hcompat
    .branch (.lt a len)
      (.seq (.op (exactAddOp φ tmp base a)) (.op (.store target (hwrite ht) tmp s)))
      (oobFaultCode tmp target)
  grow _ ht :=
    let ⟨_, hgrow, _⟩ := hm
    nomatch hgrow ht
  shrink ht :=
    let ⟨_, _, hshrink⟩ := hm
    nomatch hshrink ht
  addressSpaceLen d := .op (.copy d len)
  addressSpaceWidth d := .op (.addressSpaceWidth d target)
  load_size_pos _ _ := Nat.succ_pos _
  store_size_pos _ _ _ := Nat.succ_pos _
  grow_size_pos _ ht :=
    let ⟨_, hgrow, _⟩ := hm
    nomatch hgrow ht
  shrink_size_pos ht :=
    let ⟨_, _, hshrink⟩ := hm
    nomatch hshrink ht
  addressSpaceLen_size_pos _ := Nat.one_pos
  addressSpaceWidth_size_pos _ := Nat.one_pos
  maxSteps := 3
  view x := (x.addressSpaces target).slice (x.regs base) (x.regs len)
  inv x := x.regs len = 0 ∨ x.regs base + x.regs len ≤ (x.addressSpaces target).frontier
  owns regs idx := regs base ≤ idx ∧ idx < regs base + regs len
  headroom w regs _ := regs len = 0 ∨ regs base + regs len ≤ 2 ^ w
  headroom_mono _ h := h
  headroom_congr hr h :=
    hr base (Set.mem_insert base {len}) ▸ hr len (Set.mem_insert_of_mem base rfl) ▸ h
  owns_congr hr _ :=
    hr base (Set.mem_insert base {len}) ▸ hr len (Set.mem_insert_of_mem base rfl) ▸ Iff.rfl
  view_congr := by exact fixedSlice_view_congr
  load_spec _ _ _ := by exact fixedSlice_load_spec φ
  store_spec _ := by exact fixedSlice_store_spec φ hbt hlt _
  grow_spec {_ _ ht} :=
    let ⟨_, hgrow, _⟩ := hm
    nomatch hgrow ht
  shrink_spec {_ ht} :=
    let ⟨_, _, hshrink⟩ := hm
    nomatch hshrink ht
  addressSpaceLen_spec {_ _ x} _ _ hinv _ _ := by
    have hf :
        ((x.addressSpaces target).slice (x.regs base) (x.regs len)).frontier = x.regs len := by
      dsimp only [AddressSpace.slice]
      omega
    rw [hf]
    exact (CodeExecPeak.op rfl eval_set_reg).mono (fun _ _ h => h) (by decide)
  addressSpaceWidth_spec _ _ _ := by exact exec_addressSpaceWidth (by decide)

/-- Resizable tail slice adapter exposing `[regs base, frontier)` inside caller address space
`target` under capability weakening `hcompat`. On `shrink`, the adapter reads `frontier` with
`.addressSpaceLen tmp target` and checks `regs base < frontier`, executing an unconditional
out-of-bounds read on `target` if the tail is empty (or faulting earlier at
`.addressSpaceLen tmp target` when `¬ Fits w (x.addressSpaces target).frontier`). -/
@[expose] def tailSlice {ι_p : Type*} [DecidableEq ι_p] {σ_p : AddressSpaceSig ι_p} {B : Basis}
    {r_p : ℕ}
    (target : ι_p) (m : AddressSpaceMode) (hcompat : m ≤ σ_p target)
    (φ : exactAdditive.Simulates B)
    (base tmp : Fin r_p) (hbt : base ≠ tmp) : AddressSpaceAdapter σ_p m B r_p where
  target := target
  scratch := {tmp}
  paramRegs := {base}
  load d a :=
    .seq (.op (exactAddOp φ tmp base a)) (.op (.load d target tmp))
  store ht a s :=
    let ⟨hwrite, _, _⟩ := hcompat
    .seq (.op (exactAddOp φ tmp base a)) (.op (.store target (hwrite ht) tmp s))
  grow d ht :=
    let ⟨_, hgrow, _⟩ := hcompat
    .seq (.op (.grow d target (hgrow ht))) (.op (exactSubOp φ d d base))
  shrink ht :=
    let ⟨_, _, hshrink⟩ := hcompat
    .seq (.op (.addressSpaceLen tmp target))
      (.branch (.lt base tmp) (.op (.shrink target (hshrink ht))) (.op (.load tmp target tmp)))
  addressSpaceLen d :=
    .seq (.op (.addressSpaceLen d target)) (.op (exactSubOp φ d d base))
  addressSpaceWidth d := .op (.addressSpaceWidth d target)
  load_size_pos _ _ := Nat.succ_pos _
  store_size_pos _ _ _ := Nat.succ_pos _
  grow_size_pos _ _ := Nat.succ_pos _
  shrink_size_pos _ := Nat.succ_pos _
  addressSpaceLen_size_pos _ := Nat.succ_pos _
  addressSpaceWidth_size_pos _ := Nat.one_pos
  maxSteps := 3
  view x :=
    (x.addressSpaces target).slice (x.regs base) ((x.addressSpaces target).frontier - x.regs base)
  inv x := x.regs base ≤ (x.addressSpaces target).frontier
  owns regs idx := regs base ≤ idx
  headroom w regs pk := Fits w (regs base + pk)
  headroom_mono hab hb := hb.of_le (Nat.add_le_add_left hab _)
  headroom_congr hr h := hr base rfl ▸ h
  owns_congr hr _ := hr base rfl ▸ Iff.rfl
  view_congr := by exact tailSlice_view_congr
  load_spec _ _ _ hinv hh := by
    exact tailSlice_load_spec φ hinv (by simpa [AddressSpace.slice] using hh)
  store_spec _ hs hinv hh := by
    exact tailSlice_store_spec φ hbt _ hs hinv (by simpa [AddressSpace.slice] using hh)
  grow_spec _ hd_p hinv hh _ := by
    simpa only [AddressSpace.slice, Nat.min_self] using
      tailSlice_grow_spec φ _ hd_p hinv (by simpa [AddressSpace.slice] using hh)
  shrink_spec hinv hh := by
    exact tailSlice_shrink_spec hbt _ hinv (by simpa [AddressSpace.slice] using hh)
  addressSpaceLen_spec _ hd_p hinv hh _ := by
    simpa only [AddressSpace.slice, Nat.min_self] using
      tailSlice_addressSpaceLen_spec φ hd_p hinv (by simpa [AddressSpace.slice] using hh)
  addressSpaceWidth_spec _ _ _ := by exact exec_addressSpaceWidth (by decide)

/-- `passthrough` emits no CPU-register-width reads. -/
theorem passthrough_notReadsWidth {ι_p : Type*} [DecidableEq ι_p] {σ_p : AddressSpaceSig ι_p}
    (target : ι_p) (m : AddressSpaceMode) (hcompat : m ≤ σ_p target) (B : Basis) (r_p : ℕ) :
    (passthrough target m hcompat B r_p).NotReadsWidth where
  load _ _ := by simp [passthrough, Op.ReadsWidth]
  store _ _ _ := by simp [passthrough, Op.ReadsWidth]
  grow _ _ := by simp [passthrough, Op.ReadsWidth]
  shrink _ := by simp [passthrough, Op.ReadsWidth]
  addressSpaceLen _ := by simp [passthrough, Op.ReadsWidth]
  addressSpaceWidth _ := by simp [passthrough, Op.ReadsWidth]

/-- `fixedSlice` emits no CPU-register-width reads. -/
theorem fixedSlice_notReadsWidth {ι_p : Type*} [DecidableEq ι_p] {σ_p : AddressSpaceSig ι_p}
    {B : Basis} {r_p : ℕ} (target : ι_p) (m : AddressSpaceMode) (hm : m ≤ .readWrite .fixed)
    (hcompat : m ≤ σ_p target) (φ : exactAdditive.Simulates B) (base len tmp : Fin r_p)
    (hbt : base ≠ tmp) (hlt : len ≠ tmp) :
    (fixedSlice target m hm hcompat φ base len tmp hbt hlt).NotReadsWidth where
  load _ _ := by
    simpa [fixedSlice, exactAddOp, Op.mapSimulates, Op.ReadsWidth] using
      not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩
  store _ _ _ := by
    simpa [fixedSlice, exactAddOp, Op.mapSimulates, Op.ReadsWidth] using
      not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩
  grow _ ht :=
    let ⟨_, hgrow, _⟩ := hm
    nomatch hgrow ht
  shrink ht :=
    let ⟨_, _, hshrink⟩ := hm
    nomatch hshrink ht
  addressSpaceLen _ := by simp [fixedSlice, Op.ReadsWidth]
  addressSpaceWidth _ := by simp [fixedSlice, Op.ReadsWidth]

/-- `tailSlice` emits no CPU-register-width reads. -/
theorem tailSlice_notReadsWidth {ι_p : Type*} [DecidableEq ι_p] {σ_p : AddressSpaceSig ι_p}
    {B : Basis} {r_p : ℕ} (target : ι_p) (m : AddressSpaceMode) (hcompat : m ≤ σ_p target)
    (φ : exactAdditive.Simulates B) (base tmp : Fin r_p) (hbt : base ≠ tmp) :
    (tailSlice target m hcompat φ base tmp hbt).NotReadsWidth where
  load _ _ := by
    simpa [tailSlice, exactAddOp, Op.mapSimulates, Op.ReadsWidth] using
      not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩
  store _ _ _ := by
    simpa [tailSlice, exactAddOp, Op.mapSimulates, Op.ReadsWidth] using
      not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩
  grow _ _ := by
    simpa [tailSlice, exactSubOp, Op.mapSimulates, Op.ReadsWidth] using
      not_readsWidth_exactAdditive φ ⟨.bin .sub, by decide⟩
  shrink _ := by simp [tailSlice, Op.ReadsWidth]
  addressSpaceLen _ := by
    simpa [tailSlice, exactSubOp, Op.mapSimulates, Op.ReadsWidth] using
      not_readsWidth_exactAdditive φ ⟨.bin .sub, by decide⟩
  addressSpaceWidth _ := by simp [tailSlice, Op.ReadsWidth]

end AddressSpaceAdapter

/-! ## Slice fault lemmas -/

/-- Loading through `AddressSpaceAdapter.fixedSlice` at an index `x.regs a ≥ x.regs len` transitions
to `.fault` in `step` within at most three steps. -/
theorem fixedSlice_load_oob {ι_p : Type*} [DecidableEq ι_p] {σ_p : AddressSpaceSig ι_p} {B : Basis}
    {r_p w pc : ℕ} {target : ι_p} {m : AddressSpaceMode} (hm : m ≤ .readWrite .fixed)
    (hcompat : m ≤ σ_p target) (φ : exactAdditive.Simulates B)
    {base len tmp d a : Fin r_p} (hbt : base ≠ tmp) (hlt : len ≠ tmp)
    {caller : Program σ_p B r_p} {x : Data ι_p r_p}
    (hc : Cslib.Program.Contains caller pc
      (((AddressSpaceAdapter.fixedSlice target m hm hcompat φ base len tmp hbt hlt).load d
        a).assemble pc))
    (hoob : x.regs len ≤ x.regs a) :
    step w caller ⟨pc, x⟩ = .next ⟨pc + 1, x⟩ ∧
      (step w caller ⟨pc + 1, x⟩ = .fault ∨
        (step w caller ⟨pc + 1, x⟩ =
          .next ⟨pc + 2, x.set tmp (x.addressSpaces target).frontier⟩ ∧
          step w caller ⟨pc + 2, x.set tmp (x.addressSpaces target).frontier⟩ =
            .fault)) := by
  dsimp only [AddressSpaceAdapter.fixedSlice, Code.assemble, Cslib.Program.Code.assemble,
    Atom.toInstr, Cslib.Program.Code.size, List.cons_append, List.nil_append] at hc
  have h0 : caller[pc]? = some (.branch (.lt a len) (pc + 4)) := hc.head
  have h1 : caller[pc + 1]? = some (.op (.addressSpaceLen tmp target)) := hc.cons_tail.head
  have h2 : caller[pc + 2]? = some (.op (.load tmp target tmp)) := hc.cons_tail.cons_tail.head
  refine ⟨by simp [step, h0, Nat.not_lt.mpr hoob], ?_⟩
  by_cases hfit : Fits w (x.addressSpaces target).frontier
  · exact Or.inr ⟨by simp [step, h1, Op.eval, Data.put, hfit],
      by simp [step, h2, Op.eval, Data.set, AddressSpace.read?]⟩
  · exact Or.inl (by simp [step, h1, Op.eval, Data.put, hfit])

/-- Shrinking through `AddressSpaceAdapter.tailSlice` when
`(x.addressSpaces target).frontier ≤ x.regs base` transitions to `.fault` in `step` within at most
three steps, preventing underflow into caller cells below `regs base`. -/
theorem tailSlice_shrink_underflow {ι_p : Type*} [DecidableEq ι_p] {σ_p : AddressSpaceSig ι_p}
    {B : Basis}
    {r_p w pc : ℕ} {target : ι_p} {m : AddressSpaceMode} (hcompat : m ≤ σ_p target)
    (ht : m.canShrink = true) (φ : exactAdditive.Simulates B)
    {base tmp : Fin r_p} (hbt : base ≠ tmp)
    {caller : Program σ_p B r_p} {x : Data ι_p r_p}
    (hc : Cslib.Program.Contains caller pc
      (((AddressSpaceAdapter.tailSlice target m hcompat φ base tmp hbt).shrink ht).assemble pc))
    (hfront : (x.addressSpaces target).frontier ≤ x.regs base) :
    step w caller ⟨pc, x⟩ = .fault ∨
    (step w caller ⟨pc, x⟩ = .next ⟨pc + 1, x.set tmp (x.addressSpaces target).frontier⟩ ∧
      step w caller ⟨pc + 1, x.set tmp (x.addressSpaces target).frontier⟩ =
        .next ⟨pc + 2, x.set tmp (x.addressSpaces target).frontier⟩ ∧
      step w caller ⟨pc + 2, x.set tmp (x.addressSpaces target).frontier⟩ = .fault) := by
  dsimp only [AddressSpaceAdapter.tailSlice, Code.assemble, Cslib.Program.Code.assemble,
    Atom.toInstr, Cslib.Program.Code.size, List.cons_append, List.nil_append] at hc
  have h0 : caller[pc]? = some (.op (.addressSpaceLen tmp target)) := hc.head
  have h1 : caller[pc + 1]? = some (.branch (.lt base tmp) (pc + 4)) := hc.cons_tail.head
  have h2 : caller[pc + 2]? = some (.op (.load tmp target tmp)) := hc.cons_tail.cons_tail.head
  by_cases hfit : Fits w (x.addressSpaces target).frontier
  · have hnot : ¬ (x.set tmp (x.addressSpaces target).frontier).regs base <
        (x.set tmp (x.addressSpaces target).frontier).regs tmp := by
      simp [Data.set, Function.update_of_ne hbt, hfront]
    exact Or.inr ⟨by simp [step, h0, Op.eval, Data.put, hfit],
      by simp [step, h1, hnot],
      by simp [step, h2, Op.eval, Data.set, AddressSpace.read?]⟩
  · exact Or.inl (by simp [step, h0, Op.eval, Data.put, hfit])

end Cslib.WordRAM.AddressSpace

end

/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.StepSim
public import CslibFrontier.DataStructure.WordRAM.FourRussians.Common
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftReadOnly
import CslibFrontier.Computability.WordRAM.AddressSpace.MapPort
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Port-parametric Four-Russians table-bank lowering on address-space word RAMs

Lowers structured `MixedOpFamily` programs over an arbitrary address-space signature
`σ : AddressSpaceSig ι` to `Basis.standard` over `tableBankSig σ : AddressSpaceSig (Option ι)`,
placing a fixed, read-only, word-aligned lookup-table bank at port `none` and forwarding every
source port `i : ι` unchanged to `some i`. Cells `0` through `4 * qTab` of the table bank store the
flattened `TableBank.env` (`hdrW qTab = 4 * qTab + 1` words), with no embedded length word.

Every auxiliary register stays `0` at every source-instruction boundary. On each extended ALU
operation, `compileMixedCode` loads `bank.env` from `none`, runs the store-free `MixedSubLower`
emitter via `Code.ofCodeReadOnly`, and clears the touched environment and scratch registers via
`Code.ofCodeRegOnly`. Every other `Op` forwards as a single instruction on `some` with
`Fin.castAdd`, and every `rand` forwards as a single `rand` with the same bound. Because the lookup
code is store-free, `compileMixedCodeSubprogSim` requires neither write permission on `none` nor
`w ≤ tab.width`. Each allocated cell of `tab` only needs to fit both `tab.width` and `w`. It yields
a strict (`q = 0`, `cExit = 0`) single-`rand` `SubprogSim` with step-dilation factor
`tableStepFactor qTab nScr K₀` and no per-call prologue.

For initialization on any signature `σ`, `loadInitParamsCode` reads a trailing `[Lc, Lf, w]` triple
from a chosen port `tIn` into `subLcReg`, `subLfReg`, and `subWReg` (skipping `Lc` and leaving
`subLcReg = 0` when `loadLc = false`) without reading the CPU word
width. Given a writable port `tTab` with `σ tTab = .readWrite rm` and cell width `tabWidth ≥ w`,
`buildTableCode` builds `B.bank (hdrW qTab) w Lc Lf` and its `hdrW qTab`-word environment header at
the front of a zero-filled `tTab` (growing zeroed cells and shrinking away evaluation scratch in
`ResizeMode.full`, or building inside a pre-allocated zeroed prefix in `ResizeMode.fixed`), writes
`tableLen rm B Lc Lf` into `subLcReg`, and clears all remaining auxiliary registers to `0`.

All port-indexed declarations are universe-polymorphic in `ι`. This module is original library
infrastructure and does not formalize a cited theorem.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.tableBankSig`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.tableBankStore`: extend a signature or
  store over `ι` with a read-only table-bank port at `none`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.hdrW`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.tableLen`: environment-header word count
  and total table-bank length for each `ResizeMode`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.TableBankRep`: invariant asserting that a
  bounded address space `tab` holds an addressable `bank.env` header and an admissible,
  represented, `w`-fitting word-aligned `TableBank`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.TableBankRel`: data-level simulation
  relation between source data over `ι` and target data over `Option ι` with zeroed auxiliary
  registers and `w`-fitting source registers.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.capMixedCode`: tags uncapped
  `MixedOpFamily` structured address-space code with runtime caps `(Lc, Lf)`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.tableStepFactor`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.compileMixedCode`: per-step dilation factor
  and port-parametric compiler into `Basis.standard` over `tableBankSig σ`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.CompileMixedRel`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.compileMixedCodeSubprogSim`: abstract
  block-level simulation relation and strict `SubprogSim` certificate for `compileMixedCode` (with
  entry introduction via `compileMixedCodeSubprogSim_rel_entry`).
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.loadInitParamsCode`: 8-step (or 6-step when
  `loadLc = false`) code loading `[Lc, Lf, w]` from the end of port `tIn`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.buildTableTime`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.buildTableCode`: step bound and
  `ResizeMode`-parametric table-bank builder returning `tableLen` in `subLcReg`.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.compileMixedCode_cap_eq`: compiling
  `capMixedCode Lc Lf c` yields the same target code as compiling uncapped `c`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.compileMixedCode_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.loadInitParamsCode_not_readsWidth`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.buildTableCode_not_readsWidth`: CPU
  word-width independence of the compiler and initialization routines.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.compileMixedCodeSubprogSim_isSingleRand`:
  `compileMixedCodeSubprogSim` satisfies `StepSimCore.IsSingleRand`.
* `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.loadInitParamsCode_execPeak`,
  `Cslib.DataStructure.WordRAM.FourRussians.AddressSpace.buildTableCode_execPeak`: `CodeExecPeak`
  certificates for parameter loading and table-bank construction (for any `tabWidth ≥ w`).
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians.AddressSpace

open Cslib.Program (Contains)
open Cslib.WordRAM (Basis BinOp Fits fits_zero Cond ResizeMode AddressSpaceMode AddressSpaceSig
  AddressSpaceStore ExecBounded clear)
open Cslib.WordRAM.FourRussians (BankSpec MixedOpFamily TableBank StorageBackend LookupEmitter
  prefixIndex extendBitOps tableLayoutWords clearRangeCode clearRangeCode_not_readsWidth
  clearRangeCode_execBounded buildBankCode buildBankCode_not_readsWidth bank_rep_preserves_outside)
open Cslib.WordRAM.AddressSpace

private abbrev ExecSame {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {N : ℕ}
    (w : ℕ) (c : Code σ .standard N) (x y : Data ι N) (T : ℕ) : Prop :=
  CodeExecPeak w c x (fun z pk => z = y ∧ ∀ p, pk p = (x.addressSpaces p).frontier) T

private abbrev EmitOp (F : MixedOpFamily) (qTab nScr : ℕ) : Type :=
  ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
    Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → WordRAM.Code .standard r'

/-! ## Signature, table-bank representation, and simulation relation -/

/-- Extend an address-space signature `σ` with a dedicated read-only lookup-table port at `none`,
forwarding every source port `i : ι` to `some i` with its original capability. -/
@[expose] def tableBankSig {ι : Type*} (σ : AddressSpaceSig ι) : AddressSpaceSig (Option ι)
  | none => .readOnly
  | some i => σ i

/-- Extend a source address-space store `s` with a lookup-table bank `tab` at `none`, forwarding
every `some i` to `s i`. -/
@[expose] def tableBankStore {ι : Type*} (tab : WordRAM.AddressSpace)
    (s : AddressSpaceStore ι) : AddressSpaceStore (Option ι)
  | none => tab
  | some i => s i

private abbrev tableBankPeak {ι : Type*} (tabFr : ℕ) (pk : ι → ℕ) : Option ι → ℕ
  | none => tabFr
  | some i => pk i

/-- Number of header words stored at the start of a table bank. Cells `0` through `4 * qTab` hold
the flattened `TableBank.env`. -/
@[expose] def hdrW (qTab : ℕ) : ℕ := 4 * qTab + 1

/-- Total table-bank length produced by `buildTableCode` in resize mode `rm`. In `.full` mode,
evaluation scratch is shrunk away after construction. In `.fixed` mode, evaluation scratch stays
allocated inside the table bank. -/
@[expose] def tableLen (rm : ResizeMode) {qTab : ℕ} (B : BankSpec qTab) (Lc Lf : ℕ) : ℕ :=
  match rm with
  | .full => hdrW qTab + B.tableWords Lc Lf
  | .fixed => hdrW qTab + B.extraWords Lc Lf

/-- Representation invariant for a bounded address space `tab` holding `bank.env` at cells `0`
through `4 * qTab` and an admissible, `w`-fitting, word-aligned lookup-table bank `bank` below
`tab.frontier`. Does not require `w ≤ tab.width`. -/
structure TableBankRep {qTab : ℕ} (w : ℕ)
    (bank : TableBank StorageBackend.wordAligned qTab) (tab : WordRAM.AddressSpace) : Prop where
  /-- `tab` is bounded at its own cell width and zero at and above `tab.frontier`. -/
  bounded : tab.Bounded
  /-- `tab` holds the full `hdrW qTab`-word environment header. -/
  hdr_le : hdrW qTab ≤ tab.frontier
  /-- Every header address `0` through `4 * qTab` fits in `w` bits. -/
  hdr_fits : Fits w (4 * qTab)
  /-- All sub-table regions end at or below `tab.frontier`. -/
  tableEnd_le : bank.tableEnd ≤ tab.frontier
  /-- The bank is structurally admissible at CPU word width `w`. -/
  bank_ok : bank.Ok w
  /-- Cells `0` through `4 * qTab` store `bank.env`. -/
  mem_env : ∀ u : Fin (4 * qTab + 1), tab.mem u.val = bank.env u
  /-- Every sub-table entry of `bank` is represented in `tab.mem`. -/
  bank_rep : bank.Rep tab.mem
  /-- Every allocated cell of `tab` fits in `w` bits. -/
  mem_fits : ∀ a < tab.frontier, Fits w (tab.mem a)

/-- Data-level simulation relation between source data `x₁` over `ι` and target data `x₂` over
`Option ι` with `aux` trailing auxiliary registers. -/
structure TableBankRel {ι : Type*} {r_ds aux : ℕ} (w : ℕ) (tab : WordRAM.AddressSpace)
    (x₁ : Data ι r_ds) (x₂ : Data (Option ι) (r_ds + aux)) : Prop where
  /-- Every source register fits in `w` bits. -/
  regs_fit : ∀ j : Fin r_ds, Fits w (x₁.regs j)
  /-- Low target registers agree with the source register file. -/
  regs_left : ∀ j : Fin r_ds, x₂.regs (Fin.castAdd aux j) = x₁.regs j
  /-- Trailing auxiliary target registers are zero at source-instruction boundaries. -/
  regs_aux : ∀ j : Fin aux, x₂.regs (Fin.natAdd r_ds j) = 0
  /-- The read-only table port `none` holds `tab`. -/
  tab_eq : x₂.addressSpaces none = tab
  /-- Every forwarded port `some i` agrees with source port `i`. -/
  port_eq : ∀ i : ι, x₂.addressSpaces (some i) = x₁.addressSpaces i

/-- Zero-initialized source data relates to zero-initialized target data on `tableBankStore`. -/
theorem TableBankRel.init {ι : Type*} {r_ds aux : ℕ} (w : ℕ) (tab : WordRAM.AddressSpace)
    (s : AddressSpaceStore ι) :
    TableBankRel (r_ds := r_ds) (aux := aux) w tab (Data.init s)
      (Data.init (tableBankStore tab s)) :=
  ⟨fun _ => fits_zero w, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-- A `TableBankRel`-related target store equals `tableBankStore tab x₁.addressSpaces`. -/
theorem TableBankRel.addressSpaces_eq {ι : Type*} {r_ds aux w : ℕ} {tab : WordRAM.AddressSpace}
    {x₁ : Data ι r_ds} {x₂ : Data (Option ι) (r_ds + aux)} (h : TableBankRel w tab x₁ x₂) :
    x₂.addressSpaces = tableBankStore tab x₁.addressSpaces :=
  funext fun
    | none => h.tab_eq
    | some i => h.port_eq i

private theorem TableBankRel.frontier_le {ι : Type*} {r_ds aux w : ℕ} {tab : WordRAM.AddressSpace}
    {x₁ : Data ι r_ds} {x₂ : Data (Option ι) (r_ds + aux)} (h : TableBankRel w tab x₁ x₂) :
    (fun p => (x₂.addressSpaces p).frontier) ≤
      tableBankPeak tab.frontier (fun i => (x₁.addressSpaces i).frontier) := by
  rintro (_ | i)
  · exact (congrArg WordRAM.AddressSpace.frontier h.tab_eq).le
  · exact (congrArg WordRAM.AddressSpace.frontier (h.port_eq i)).le

private theorem TableBankRel.set {ι : Type*} {r_ds aux w v : ℕ} {tab : WordRAM.AddressSpace}
    {x₁ : Data ι r_ds} {x₂ : Data (Option ι) (r_ds + aux)} (h : TableBankRel w tab x₁ x₂)
    (d : Fin r_ds) (hv : Fits w v) :
    TableBankRel w tab (x₁.set d v) (x₂.set (Fin.castAdd aux d) v) where
  regs_fit j := by
    by_cases hj : j = d <;> simp [Data.set, hj, hv, h.regs_fit j]
  regs_left j := by
    by_cases hj : j = d
    · simp [Data.set, hj]
    · simp [Data.set, hj, (Fin.castAdd_injective r_ds aux).ne hj, h.regs_left j]
  regs_aux j := by
    rw [Data.set_regs, Function.update_of_ne (Fin.castAdd_ne_natAdd d j).symm]
    exact h.regs_aux j
  tab_eq := h.tab_eq
  port_eq := h.port_eq

/-! ## Basis capping and shared instruction helpers -/

/-- Tag uncapped `MixedOpFamily` structured address-space code with runtime caps `(Lc, Lf)`. -/
@[expose] def capMixedCode {ι : Type*} {σ : AddressSpaceSig ι} {F : MixedOpFamily} {B : Basis}
    {r : ℕ} (Lc Lf : ℕ) (c : Code σ (F.toBasis B none none) r) :
    Code σ (F.toBasis B (some Lc) (some Lf)) r :=
  c.map (fun
    | .op (.const d v) => .op (.const d v)
    | .op (.copy d s) => .op (.copy d s)
    | .op (.alu f d args) => .op (.alu f d args)
    | .op (.load d t a) => .op (.load d t a)
    | .op (.store t ht a s) => .op (.store t ht a s)
    | .op (.grow d t ht) => .op (.grow d t ht)
    | .op (.shrink t ht) => .op (.shrink t ht)
    | .op (.addressSpaceLen d t) => .op (.addressSpaceLen d t)
    | .op (.addressSpaceWidth d t) => .op (.addressSpaceWidth d t)
    | .rand d s => .rand d s) id

private abbrev stdBin {ι : Type*} {σ : AddressSpaceSig ι} {r : ℕ} (f : BinOp) (d i j : Fin r) :
    Op σ .standard r :=
  .alu (.bin f) d ![i, j]

private theorem execPeak_stdBin {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {r w : ℕ}
    {x : Data ι r} {f : BinOp} {d i j : Fin r} {v : ℕ}
    (hev : f.eval (x.regs i) (x.regs j) = v) (hfit : Fits w v) :
    ExecSame (σ := σ) w (.op (stdBin f d i j)) x (x.set d v) 1 := by
  refine .op ?_ ⟨rfl, fun _ => max_self _⟩
  change (some (f.eval (x.regs i) (x.regs j))).bind (x.put w d) = some (x.set d v)
  rw [hev, Option.bind_some]
  exact Data.put_eq_some.mpr ⟨hfit, rfl⟩

private theorem execPeak_clearRange {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {N w : ℕ}
    (base k : ℕ) (hk : base + k ≤ N) (x : Data ι N) :
    ∃ y : Data ι N,
      ExecSame (σ := σ) w (Code.ofCodeRegOnly (clearRangeCode (B := .standard) base k hk)) x y k ∧
      y.addressSpaces = x.addressSpaces ∧
      (∀ i : Fin N, i.val < base ∨ base + k ≤ i.val → y.regs i = x.regs i) ∧
      (∀ j : Fin N, base ≤ j.val → j.val < base + k → y.regs j = 0) := by
  obtain ⟨y₀, hy₀, _, hp, hz⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := 0) base k hk ⟨x.regs, fun _ => 0⟩
  exact ⟨⟨y₀.regs, x.addressSpaces⟩, CodeExecPeak.of_execBounded_zero hy₀, rfl, hp, hz⟩

private theorem subEnvScr_le {r_ds qTab nScr mScr : ℕ} (hm : nScr ≤ mScr) :
    r_ds + 5 + (4 * qTab + 1 + nScr) ≤ r_ds + subAuxCount qTab mScr := by
  dsimp only [subAuxCount]
  omega

private theorem subAuxTail_eq (r_ds qTab mScr : ℕ) :
    r_ds + 1 + (subAuxCount qTab mScr - 1) = r_ds + subAuxCount qTab mScr := by
  dsimp only [subAuxCount]
  omega

private theorem frontier_eq_of_port {ι : Type*} {N : ℕ} {t : ι} {u v : Data ι N}
    (hs : (v.addressSpaces t).frontier = (u.addressSpaces t).frontier)
    (ho : ∀ p, p ≠ t → v.addressSpaces p = u.addressSpaces p) (p : ι) :
    (v.addressSpaces p).frontier = (u.addressSpaces p).frontier :=
  open scoped Classical in if hp : p = t then hp ▸ hs else by rw [ho p hp]

private def loadEnvCode {ι : Type*} {σ : AddressSpaceSig ι} (r_ds qTab mScr : ℕ) :
    (k : ℕ) → k ≤ 4 * qTab + 1 → Code (tableBankSig σ) .standard (r_ds + subAuxCount qTab mScr)
  | 0, _ => .skip
  | k + 1, hk =>
    let reg := subEnvReg r_ds qTab mScr ⟨k, hk⟩
    .seq (loadEnvCode r_ds qTab mScr k (Nat.le_of_succ_le hk))
      (.seq (.op (.const reg k)) (.op (.load reg none reg)))

private theorem loadEnvCode_not_readsWidth {ι : Type*} {σ : AddressSpaceSig ι}
    (r_ds qTab mScr k : ℕ) (hk : k ≤ 4 * qTab + 1) :
    ¬(loadEnvCode (σ := σ) r_ds qTab mScr k hk).ReadsWidth := by
  induction k with
  | zero => simp [loadEnvCode]
  | succ _ ih => simp [loadEnvCode, Op.ReadsWidth, ih]

private theorem loadEnvCode_exec {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {r_ds qTab mScr w : ℕ} (x : Data (Option ι) (r_ds + subAuxCount qTab mScr))
    (k : ℕ) (hk : k ≤ 4 * qTab + 1)
    (hfr : k ≤ (x.addressSpaces none).frontier) (hfit : Fits w (4 * qTab))
    (hmem : ∀ j < k, Fits w ((x.addressSpaces none).mem j)) :
    ∃ y, ExecSame (σ := tableBankSig σ) w (loadEnvCode r_ds qTab mScr k hk) x y (2 * k) ∧
      y.addressSpaces = x.addressSpaces ∧
      (∀ j (hj : j < k), y.regs (subEnvReg r_ds qTab mScr ⟨j, lt_of_lt_of_le hj hk⟩) =
        (x.addressSpaces none).mem j) ∧
      (∀ reg, (∀ j (hj : j < k), reg ≠ subEnvReg r_ds qTab mScr ⟨j, lt_of_lt_of_le hj hk⟩) →
        y.regs reg = x.regs reg) := by
  induction k with
  | zero =>
    exact ⟨x, .skip ⟨rfl, fun _ => rfl⟩, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨y₁, hy₁, has₁, hgot₁, hpres₁⟩ := ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hfr)
      (fun j hj => hmem j (Nat.lt_succ_of_lt hj))
    let reg := subEnvReg r_ds qTab mScr ⟨k, hk⟩
    let v := (x.addressSpaces none).mem k
    have hld := CodeExecPeak.load (σ := tableBankSig σ) (B := .standard) (x := y₁.set reg k)
      (d := reg) (a := reg) (t := none)
      (by simpa [Data.set, has₁] using hfr)
      (by simpa [Data.set, has₁] using hmem k (Nat.lt_succ_self k))
    have hstep : CodeExecPeak (σ := tableBankSig σ) w _ y₁
        (fun z pk => z = y₁.set reg v ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 :=
      CodeExecPeak.seq_eq_same
        (CodeExecPeak.const (σ := tableBankSig σ) (B := .standard) (x := y₁) (d := reg)
          (hfit.of_le (Nat.le_of_succ_le_succ hk))) (fun _ => le_rfl)
        (hld.mono (fun _ _ ⟨hz, hpk⟩ => ⟨by simpa [Data.set, has₁, v] using hz,
          fun p => by simpa [Data.set, has₁] using hpk p⟩) le_rfl)
    refine ⟨y₁.set reg v, (CodeExecPeak.seq_eq_same hy₁ (fun p => by rw [has₁]) hstep).mono_bound
        (by omega), has₁, fun j hj => ?_, fun r' hr' => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hne : subEnvReg r_ds qTab mScr ⟨j, lt_of_lt_of_le hlt (Nat.le_of_succ_le hk)⟩ ≠ reg :=
          fun h => Nat.ne_of_lt hlt (congrArg Fin.val (subEnvReg_inj h))
        simpa [Data.set, Function.update_of_ne hne] using hgot₁ j hlt
      · simp [Data.set, reg, v]
    · rw [Data.set_regs, Function.update_of_ne (hr' k (Nat.lt_succ_self k))]
      exact hpres₁ r' fun j hj => hr' j (Nat.lt_succ_of_lt hj)

/-! ## Port-parametric mixed-operation compiler and simulation -/

/-- Uniform per-instruction step-dilation factor of `compileMixedCode`. Always at least `3` because
each extended ALU operation loads and clears `4 * qTab + 1` environment registers. -/
@[expose] def tableStepFactor (qTab nScr K₀ : ℕ) : ℕ :=
  K₀ + 3 * (4 * qTab + 1) + nScr

private def liftStdOp {ι : Type*} {σ : AddressSpaceSig ι} {r_ds : ℕ} (aux : ℕ)
    (o : Op σ .standard r_ds) : Op (tableBankSig σ) .standard (r_ds + aux) :=
  (o.mapPort some (fun _ => le_rfl)).rename (Fin.castAdd aux)

private def compileMixedOp {ι : Type*} {σ : AddressSpaceSig ι} {F : MixedOpFamily}
    {r_ds qTab nScr mScr : ℕ} {lc lf : Option ℕ} (hm : nScr ≤ mScr)
    (emitOp : EmitOp F qTab nScr) :
    Op σ (F.toBasis .standard lc lf) r_ds →
      Code (tableBankSig σ) .standard (r_ds + subAuxCount qTab mScr)
  | .const d v => .op (liftStdOp _ (.const d v))
  | .copy d s => .op (liftStdOp _ (.copy d s))
  | .alu (.inl f) d args => .op (liftStdOp _ (.alu f d args))
  | .alu (.inr i) d args =>
    let lift := Fin.castAdd (subAuxCount qTab mScr)
    .seq (loadEnvCode r_ds qTab mScr (4 * qTab + 1) le_rfl)
      (.seq (Code.ofCodeReadOnly none
          (emitOp (subEnvReg r_ds qTab mScr) i (lift (args ⟨0, Nat.zero_lt_two⟩))
            (lift (args ⟨1, Nat.one_lt_two⟩)) (lift d) (subScrReg r_ds qTab mScr hm)))
        (Code.ofCodeRegOnly
          (clearRangeCode (r_ds + 5) (4 * qTab + 1 + nScr) (subEnvScr_le hm))))
  | .load d t a => .op (liftStdOp _ (.load d t a))
  | .store t ht a s => .op (liftStdOp _ (.store t ht a s))
  | .grow d t ht => .op (liftStdOp _ (.grow d t ht))
  | .shrink t ht => .op (liftStdOp _ (.shrink t ht))
  | .addressSpaceLen d t => .op (liftStdOp _ (.addressSpaceLen d t))
  | .addressSpaceWidth d t => .op (liftStdOp _ (.addressSpaceWidth d t))

private def compileMixedMacro {ι : Type*} {σ : AddressSpaceSig ι} {F : MixedOpFamily}
    {r_ds qTab nScr mScr : ℕ} {lc lf : Option ℕ} (hm : nScr ≤ mScr)
    (emitOp : EmitOp F qTab nScr) :
    CodeMacro σ (F.toBasis .standard lc lf) r_ds
      (tableBankSig σ) .standard (r_ds + subAuxCount qTab mScr) where
  fOp := compileMixedOp hm emitOp
  fRand d s := .rand (Fin.castAdd _ d) (Fin.castAdd _ s)
  fCond := .direct (Cond.rename (Fin.castAdd _))

/-- Compile structured `MixedOpFamily` code over `σ` to `Basis.standard` over `tableBankSig σ`,
reading the precomputed table bank from port `none` and forwarding all source ports to `some`. -/
def compileMixedCode {ι : Type*} {σ : AddressSpaceSig ι} {F : MixedOpFamily}
    {r_ds qTab nScr mScr : ℕ} {lc lf : Option ℕ} (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → WordRAM.Code .standard r')
    (c : Code σ (F.toBasis .standard lc lf) r_ds) :
    Code (tableBankSig σ) .standard (r_ds + subAuxCount qTab mScr) :=
  (compileMixedMacro hm emitOp).compileCode c

/-- `compileMixedCode` produces identical target code on `capMixedCode Lc Lf c` and uncapped `c`. -/
theorem compileMixedCode_cap_eq {ι : Type*} {σ : AddressSpaceSig ι} {F : MixedOpFamily}
    {r_ds qTab nScr mScr Lc Lf : ℕ} (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → WordRAM.Code .standard r')
    (c : Code σ (F.toBasis .standard none none) r_ds) :
    compileMixedCode hm emitOp (capMixedCode Lc Lf c) = compileMixedCode hm emitOp c := by
  unfold compileMixedCode capMixedCode
  apply CodeMacro.compileCode_map
  · intro o
    cases o with
    | alu f _ _ => cases f <;> exact ⟨_, rfl, rfl⟩
    | _ => exact ⟨_, rfl, rfl⟩
  · exact fun d s => ⟨d, s, rfl, rfl⟩
  · rfl

/-- `compileMixedCode` preserves `¬ReadsWidth` when `emitOp` never reads the CPU word width. -/
theorem compileMixedCode_not_readsWidth {ι : Type*} {σ : AddressSpaceSig ι} {F : MixedOpFamily}
    {r_ds qTab nScr mScr : ℕ} {lc lf : Option ℕ} (hm : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → WordRAM.Code .standard r'}
    (hnw : ∀ {r'} env i rk rx dst scr, ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {c : Code σ (F.toBasis .standard lc lf) r_ds} (hc : ¬c.ReadsWidth) :
    ¬(compileMixedCode hm emitOp c).ReadsWidth := by
  refine CodeMacro.compileCode_not_readsWidth (fun o ho => ?_)
    (fun _ _ => by simp [compileMixedMacro]) trivial hc
  cases o with
  | alu f _ _ =>
    cases f with
    | inl _ =>
      simpa [compileMixedMacro, compileMixedOp, liftStdOp, Op.rename, Op.mapPort, Op.ReadsWidth,
        MixedOpFamily.toBasis, extendBitOps] using ho
    | inr _ =>
      simp only [compileMixedMacro, compileMixedOp, Code.readsWidth_seq, not_or]
      exact ⟨loadEnvCode_not_readsWidth _ _ _ _ _,
        mt (Code.readsWidth_ofCodeReadOnly _ _).mp (hnw _ _ _ _ _ _),
        mt (Code.readsWidth_ofCodeRegOnly _).mp (clearRangeCode_not_readsWidth _ _ _)⟩
  | _ => simp [compileMixedMacro, compileMixedOp, liftStdOp, Op.rename, Op.mapPort, Op.ReadsWidth]

section CompileExec

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {F : MixedOpFamily}
  {qTab nScr K₀ aMax w₀ r_ds mScr w Lc Lf : ℕ}
  {bank : TableBank StorageBackend.wordAligned qTab} {tab : WordRAM.AddressSpace}

private theorem eval_mapPort_some (tab : WordRAM.AddressSpace) (o : Op σ .standard r_ds)
    (x : Data ι r_ds) :
    (o.mapPort (σ₂ := tableBankSig σ) some (fun _ => le_rfl)).eval w
        ⟨x.regs, tableBankStore tab x.addressSpaces⟩ =
      (o.eval w x).map fun y => ⟨y.regs, tableBankStore tab y.addressSpaces⟩ := by
  have hemb : Data.embedPort (ι₁ := ι) (r := r_ds) some (fun _ => tab) =
      fun z : Data ι r_ds => ⟨z.regs, tableBankStore tab z.addressSpaces⟩ := by
    refine funext fun z => Data.ext rfl (funext fun p => ?_)
    cases p <;> dsimp only [Data.embedPort, tableBankStore]
    · exact Function.extend_apply' _ _ none (fun ⟨_, h⟩ => Option.some_ne_none _ h)
    · exact (Option.some_injective ι).extend_apply _ _ _
  have h := Op.eval_mapPort (σ₂ := tableBankSig σ) some (Option.some_injective ι)
    (fun _ => le_rfl) (fun _ => tab) w o x
  rwa [hemb] at h

private theorem compileMixedAluInr_exec (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hm : nScr ≤ mScr) (hops : bank.ops = L.B.subOps) (hcaps : bank.caps = L.B.cap Lc Lf)
    (haw : max (aMax * Lf) w₀ ≤ w) (htab : TableBankRep w bank tab)
    {x₁ : Data ι r_ds} {x₂ : Data (Option ι) (r_ds + subAuxCount qTab mScr)}
    (hrel : TableBankRel w tab x₁ x₂) (i : Fin (F.qCompat + F.qFriendly)) (d : Fin r_ds)
    (args : Fin ((F.toBasis .standard (some Lc) (some Lf)).Arity (.inr i)) → Fin r_ds) {v : ℕ}
    (hfv : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) (x₁.regs ∘ args) = some v) :
    ExecSame (σ := tableBankSig σ) w
      (compileMixedOp (lc := some Lc) (lf := some Lf) hm L.emitOp (.alu (.inr i) d args))
      x₂ (x₂.set (Fin.castAdd _ d) v) (tableStepFactor qTab nScr K₀) := by
  let lift : Fin r_ds → Fin (r_ds + subAuxCount qTab mScr) := Fin.castAdd _
  obtain ⟨y₁, hy₁, has₁, hgot₁, hpres₁⟩ := loadEnvCode_exec (σ := σ) (w := w) x₂ _ le_rfl
    (hrel.tab_eq.symm ▸ htab.hdr_le) htab.hdr_fits
    (fun j hj => hrel.tab_eq.symm ▸ htab.mem_fits j (lt_of_lt_of_le hj htab.hdr_le))
  have hnone₁ : y₁.addressSpaces none = tab := (congrFun has₁ none).trans hrel.tab_eq
  have henv₁ (u : Fin (4 * qTab + 1)) : y₁.regs (subEnvReg r_ds qTab mScr u) = bank.env u :=
    (hgot₁ u.val u.isLt).trans ((congrArg (fun b => b.mem u.val) hrel.tab_eq).trans
      (htab.mem_env u))
  have hy₁_regs (reg : Fin (r_ds + subAuxCount qTab mScr)) : Fits w (y₁.regs reg) := by
    by_cases he : ∃ u, reg = subEnvReg r_ds qTab mScr u
    · exact he.elim fun u hu => hu ▸ (henv₁ u).symm ▸ bank.env_bounded htab.bank_ok u
    · rw [hpres₁ reg fun j hj h => he ⟨⟨j, hj⟩, h⟩]
      exact Fin.addCases (fun k => (hrel.regs_left k).symm ▸ hrel.regs_fit k)
        (fun k => (hrel.regs_aux k).symm ▸ fits_zero w) reg
  have hmem_all : ∀ a, Fits w (tab.mem a) :=
    WordRAM.AddressSpace.Bounded.mem_fits (t := ⟨w, tab.frontier, tab.mem⟩)
      ⟨htab.mem_fits, htab.bounded.2⟩
  have harg : ![y₁.regs (lift (args ⟨0, Nat.zero_lt_two⟩)),
      y₁.regs (lift (args ⟨1, Nat.one_lt_two⟩))] = x₁.regs ∘ args := funext fun j => by
    fin_cases j <;> exact (hpres₁ _ fun u hu => sub_lt5_ne_env (Nat.lt_add_right 5 (args _).isLt)
      ⟨u, hu⟩).trans (hrel.regs_left _)
  obtain ⟨y₂, hy₂, _, hy₂d, hy₂r⟩ := L.hstep bank (subEnvReg r_ds qTab mScr) i
    (lift (args ⟨0, Nat.zero_lt_two⟩)) (lift (args ⟨1, Nat.one_lt_two⟩)) (lift d)
    (subScrReg r_ds qTab mScr hm) (y₁.toWordRAMData none) v hops hcaps htab.bank_ok
    (by simpa [Data.toWordRAMData, hnone₁] using htab.bank_rep) haw (subScrReg_inj hm)
    (fun j => ⟨subScr_ne_left hm j _, subScr_ne_left hm j _, subScr_ne_left hm j _,
      subScr_ne_env hm j⟩)
    ⟨hy₁_regs, fun a => by simpa [Data.toWordRAMData, hnone₁] using hmem_all a⟩
    (funext henv₁) (harg ▸ hfv)
  have e2 := CodeExecPeak.of_execBounded_storeFree (σ := tableBankSig σ) (t := none)
    (L.hstoreFree _ _ _ _ _ _) (hnone₁.symm ▸ htab.tableEnd_le)
    (fun a ha => hnone₁.symm ▸ htab.mem_fits a (ha.trans_le htab.tableEnd_le)) hy₂
  obtain ⟨z₃, e3, has₃, hp₃, hz₃⟩ := execPeak_clearRange (σ := tableBankSig σ) (w := w)
    (r_ds + 5) (4 * qTab + 1 + nScr) (subEnvScr_le hm) ⟨y₂.regs, y₁.addressSpaces⟩
  have hz₃_eq : z₃ = x₂.set (lift d) v := by
    refine Data.ext (funext fun reg => ?_) (has₃.trans has₁)
    by_cases hmid : r_ds + 5 ≤ reg.val ∧ reg.val < r_ds + 5 + (4 * qTab + 1 + nScr)
    · have hnat : reg = Fin.natAdd r_ds ⟨reg.val - r_ds, by omega⟩ :=
        Fin.ext (by simp [Nat.add_sub_cancel' (show r_ds ≤ reg.val by omega)])
      rw [hz₃ reg hmid.1 hmid.2, Data.set_regs, hnat,
        Function.update_of_ne (Fin.castAdd_ne_natAdd d _).symm, hrel.regs_aux]
    · rw [hp₃ reg (by omega)]
      by_cases hd : reg = lift d
      · simpa [hd, Data.set] using hy₂d
      · rw [Data.set_regs, Function.update_of_ne hd]
        refine (hy₂r reg hd fun j h => hmid ?_).trans (hpres₁ reg fun j hj h => hmid ?_)
        · simp only [← h, subScrReg]
          omega
        · simp only [h, subEnvReg]
          omega
  exact CodeExecPeak.mono_bound (CodeExecPeak.seq_eq_same hy₁ (fun p => by rw [has₁]) <|
    CodeExecPeak.seq_eq_same e2 (fun _ => le_rfl) <|
      e3.mono (fun _ _ ⟨hz, hpk⟩ => ⟨hz.trans hz₃_eq, fun p => by rw [hpk p, has₁]⟩) le_rfl)
    (by
      dsimp only [tableStepFactor]
      omega)

private theorem compileMixedOp_sound (L : MixedSubLower F qTab nScr K₀ aMax w₀) (hm : nScr ≤ mScr)
    (hops : bank.ops = L.B.subOps) (hcaps : bank.caps = L.B.cap Lc Lf)
    (haw : max (aMax * Lf) w₀ ≤ w) (htab : TableBankRep w bank tab)
    {o : Op σ (F.toBasis .standard (some Lc) (some Lf)) r_ds}
    {x₁ y₁ : Data ι r_ds} {x₂ : Data (Option ι) (r_ds + subAuxCount qTab mScr)}
    (hrel : TableBankRel w tab x₁ x₂) (ho : o.eval w x₁ = some y₁) :
    CodeExecPeak (σ := tableBankSig σ) w
      (compileMixedOp (lc := some Lc) (lf := some Lf) hm L.emitOp o) x₂
      (fun y₂ pk => TableBankRel w tab y₁ y₂ ∧
        pk ≤ tableBankPeak tab.frontier
          ((fun i => (x₁.addressSpaces i).frontier) ⊔ (fun i => (y₁.addressSpaces i).frontier)))
      (tableStepFactor qTab nScr K₀) := by
  have hstd (o' : Op σ .standard r_ds) (he : o'.eval w x₁ = some y₁) :
      CodeExecPeak (σ := tableBankSig σ) w (.op (liftStdOp (subAuxCount qTab mScr) o')) x₂
        (fun y₂ pk => TableBankRel w tab y₁ y₂ ∧
          pk ≤ tableBankPeak tab.frontier
            ((fun i => (x₁.addressSpaces i).frontier) ⊔ (fun i => (y₁.addressSpaces i).frontier)))
        (tableStepFactor qTab nScr K₀) := by
    have hinj := Fin.castAdd_injective r_ds (subAuxCount qTab mScr)
    have hcm : x₂.comap (Fin.castAdd _) = ⟨x₁.regs, tableBankStore tab x₁.addressSpaces⟩ :=
      Data.ext (funext hrel.regs_left) hrel.addressSpaces_eq
    have hev : (liftStdOp (subAuxCount qTab mScr) o').eval w x₂ =
        some ((⟨y₁.regs, tableBankStore tab y₁.addressSpaces⟩ : Data (Option ι) r_ds).extend
          (Fin.castAdd _) x₂) := by
      rw [liftStdOp, Op.eval_rename hinj, hcm, eval_mapPort_some, he, Option.map_some,
        Option.map_some]
    refine (CodeExecPeak.op hev ⟨⟨Op.eval_regs_fits hrel.regs_fit he,
      fun j => Data.extend_regs_apply hinj _ _ j,
      fun j => (Data.extend_regs_of_notMem _ _ fun ⟨k, hk⟩ =>
        Fin.castAdd_ne_natAdd k j hk).trans (hrel.regs_aux j),
      rfl, fun _ => rfl⟩, ?_⟩).mono_bound (by
        dsimp only [tableStepFactor]
        omega)
    rintro (_ | i)
    · simp [hrel.tab_eq, tableBankStore, tableBankPeak]
    · simp [hrel.port_eq i, tableBankStore, tableBankPeak]
  cases o with
  | alu f d args =>
    cases f with
    | inl g => exact hstd (.alu g d args) ho
    | inr i =>
      obtain ⟨v, hfv, hput⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp hput
      refine (compileMixedAluInr_exec L hm hops hcaps haw htab hrel i d args hfv).mono
        (fun _ _ ⟨hz, hpk⟩ => ⟨hz ▸ hrel.set d hv, fun p => ?_⟩) le_rfl
      rw [hpk p]
      cases p with
      | none => simp [hrel.tab_eq, tableBankPeak]
      | some j => simp [hrel.port_eq j, tableBankPeak, Data.set]
  | const d v => exact hstd (.const d v) ho
  | copy d s => exact hstd (.copy d s) ho
  | load d t a => exact hstd (.load d t a) ho
  | store t ht a s => exact hstd (.store t ht a s) ho
  | grow d t ht => exact hstd (.grow d t ht) ho
  | shrink t ht => exact hstd (.shrink t ht) ho
  | addressSpaceLen d t => exact hstd (.addressSpaceLen d t) ho
  | addressSpaceWidth d t => exact hstd (.addressSpaceWidth d t) ho

private theorem compileMixedMacro_singleRand (hm : nScr ≤ mScr) (emitOp : EmitOp F qTab nScr) :
    (compileMixedMacro (σ := σ) (r_ds := r_ds) (lc := some Lc) (lf := some Lf) hm emitOp).SingleRand
      w w (TableBankRel w tab) (fun _ => True) (tableBankPeak tab.frontier)
      (tableStepFactor qTab nScr K₀) := by
  intro dst src x₁ x₂ _ pc₂ hrel hfit _ hp
  have hreg := hrel.regs_left src
  have hfr : frontierOf (⟨pc₂, x₂⟩ : State (Option ι) _) ≤
      tableBankPeak tab.frontier (fun i => (x₁.addressSpaces i).frontier) := hrel.frontier_le
  refine ⟨⟨pc₂, x₂⟩, 0, Fin.castAdd _ dst, Fin.castAdd _ src, .refl hfr, hp.head, hreg,
    hreg.symm ▸ hfit, fun j => ⟨x₂.set (Fin.castAdd _ dst) j.val, 0, ?_, .refl hfr,
      hrel.set dst (hfit.of_le (Nat.lt_succ_iff.mp j.isLt))⟩⟩
  dsimp only [tableStepFactor]
  omega

private def compileMixedMacroSound (L : MixedSubLower F qTab nScr K₀ aMax w₀) (hm : nScr ≤ mScr)
    (hops : bank.ops = L.B.subOps) (hcaps : bank.caps = L.B.cap Lc Lf)
    (haw : max (aMax * Lf) w₀ ≤ w) (htab : TableBankRep w bank tab) :
    (compileMixedMacro (σ := σ) (r_ds := r_ds) (lc := some Lc) (lf := some Lf)
      hm L.emitOp).Sound w w where
  dataRel := TableBankRel w tab
  opOk := fun _ => True
  randOk := True
  peakOk := fun _ => True
  peakOk_anti := fun _ _ => trivial
  peakMap := tableBankPeak tab.frontier
  peakMap_mono _ _ hfg := by
    rintro (_ | i)
    · exact le_rfl
    · exact hfg i
  c := tableStepFactor qTab nScr K₀
  c_pos := by
    dsimp only [tableStepFactor]
    omega
  q := 0
  q_lt_one := zero_lt_one
  frontier_le := TableBankRel.frontier_le
  op_size_pos := fun {o} _ => by
    cases o with
    | alu f _ _ =>
      cases f with
      | inl _ => simp [compileMixedMacro, compileMixedOp]
      | inr _ => simp [compileMixedMacro, compileMixedOp, loadEnvCode]
    | _ => simp [compileMixedMacro, compileMixedOp]
  op_sound _ hrel ho _ := compileMixedOp_sound L hm hops hcaps haw htab hrel ho
  rand_sound _ := by
    intro _ _ _ _ _ _ hrel hfit hok hp
    refine CodeMacro.SingleRand.geomExec (peakOk := fun _ => True) ?_ hrel hfit hok hp
    intro _ _ _ _ _ _
    exact compileMixedMacro_singleRand hm L.emitOp
  condSound := .direct fun {cd _ _} hrel => by
    cases cd <;> simp [Cond.rename, Cond.Holds, hrel.regs_left]

end CompileExec

section SubprogSim

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {F : MixedOpFamily}
  {qTab nScr K₀ aMax w₀ r_ds mScr w Lc Lf : ℕ}
  (L : MixedSubLower F qTab nScr K₀ aMax w₀) (hm : nScr ≤ mScr)
  {bank : TableBank StorageBackend.wordAligned qTab} {tab : WordRAM.AddressSpace}
  (hops : bank.ops = L.B.subOps) (hcaps : bank.caps = L.B.cap Lc Lf)
  (haw : max (aMax * Lf) w₀ ≤ w) (htab : TableBankRep w bank tab)

/-- Abstract block-level simulation relation backing `compileMixedCodeSubprogSim`. Introduce entry
pairs with `compileMixedCodeSubprogSim_rel_entry`. -/
def CompileMixedRel (code : Code σ (F.toBasis .standard (some Lc) (some Lf)) r_ds) (pc₂ : ℕ)
    (s₁ : State ι r_ds) (s₂ : State (Option ι) (r_ds + subAuxCount qTab mScr)) : Prop :=
  (compileMixedMacroSound (σ := σ) (r_ds := r_ds) L hm hops hcaps haw htab).BlockRel code pc₂ s₁ s₂

variable {code : Code σ (F.toBasis .standard (some Lc) (some Lf)) r_ds}
  {p₂ : Program (tableBankSig σ) .standard (r_ds + subAuxCount qTab mScr)} {pc₂ : ℕ}
  (hp₂ : Contains p₂ pc₂ ((compileMixedCode hm L.emitOp code).assemble pc₂))

/-- Strict (`q = 0`, `cExit = 0`) `SubprogSim` simulating capped `MixedOpFamily` code `code.program`
by any flat target program `p₂` containing `(compileMixedCode hm L.emitOp code).assemble pc₂` at
`pc₂`, with `c = tableStepFactor qTab nScr K₀`, `peakOk = fun _ => True`,
`peakMap pk = fun | none => tab.frontier | some i => pk i`, and `ExitRel = TableBankRel w tab`.
Requires no `w ≤ tab.width` bound and no write permission on `none`. -/
@[expose] def compileMixedCodeSubprogSim :
    SubprogSim w w code.program p₂ (pc₂ + (compileMixedCode hm L.emitOp code).size) where
  Rel := CompileMixedRel L hm hops hcaps haw htab code pc₂
  peakOk := fun _ => True
  peakOk_anti := fun _ _ => trivial
  peakMap pk
    | none => tab.frontier
    | some i => pk i
  peakMap_mono := by
    rintro _ _ hfg (_ | i)
    · exact le_rfl
    · exact hfg i
  c := tableStepFactor qTab nScr K₀
  c_pos := by
    dsimp only [tableStepFactor]
    omega
  q := 0
  q_lt_one := zero_lt_one
  frontier_le := by
    exact ((compileMixedMacroSound L hm hops hcaps haw htab).toSubprogSim
      hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)).frontier_le
  det_step := by
    exact ((compileMixedMacroSound L hm hops hcaps haw htab).toSubprogSim
      hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)).det_step
  rand_step := by
    exact ((compileMixedMacroSound L hm hops hcaps haw htab).toSubprogSim
      hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)).rand_step
  cExit := 0
  ExitRel := TableBankRel w tab
  exit_step := by
    exact ((compileMixedMacroSound L hm hops hcaps haw htab).toSubprogSim
      hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)).exit_step

/-- Establish the entry relation of `compileMixedCodeSubprogSim` from `TableBankRel w tab x₁ x₂`. -/
theorem compileMixedCodeSubprogSim_rel_entry
    {x₁ : Data ι r_ds} {x₂ : Data (Option ι) (r_ds + subAuxCount qTab mScr)}
    (hdata : TableBankRel w tab x₁ x₂) :
    CompileMixedRel L hm hops hcaps haw htab code pc₂ ⟨0, x₁⟩ ⟨pc₂, x₂⟩ :=
  (compileMixedMacroSound L hm hops hcaps haw htab).blockRel_entry hdata

/-- `compileMixedCodeSubprogSim` simulates each source `Instr.rand` with a single target
`Instr.rand` of the same bound. -/
theorem compileMixedCodeSubprogSim_isSingleRand :
    (compileMixedCodeSubprogSim L hm hops hcaps haw htab hp₂).IsSingleRand := by
  refine (compileMixedMacroSound L hm hops hcaps haw htab).toSubprogSim_isSingleRand
    hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial) ?_
  intro _ _ _ _ _ _
  exact compileMixedMacro_singleRand hm L.emitOp

end SubprogSim

/-! ## Parameter loading and table-bank construction -/

private def decLoadPort {ι : Type*} {σ : AddressSpaceSig ι} {N : ℕ}
    (tIn : ι) (rIdx rOne dst : Fin N) : Code σ .standard N :=
  .seq (.op (stdBin .sub rIdx rIdx rOne)) (.op (.load dst tIn rIdx))

private theorem decLoadPort_exec {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {N w k v : ℕ} {tIn : ι} {rIdx rOne dst : Fin N} {x : Data ι N}
    (hidx : x.regs rIdx = k + 1) (hone : x.regs rOne = 1)
    (hlt : k < (x.addressSpaces tIn).frontier) (hfk : Fits w k)
    (hmem : (x.addressSpaces tIn).mem k = v) (hfv : Fits w v) :
    ExecSame (σ := σ) w (decLoadPort tIn rIdx rOne dst) x ((x.set rIdx k).set dst v) 2 :=
  CodeExecPeak.seq_eq_same
    (execPeak_stdBin (σ := σ) (x := x) (f := .sub) (d := rIdx) (i := rIdx) (j := rOne)
      (v := k) (by simp [hidx, hone]) hfk) (fun _ => le_rfl)
    ((CodeExecPeak.load (σ := σ) (B := .standard) (x := x.set rIdx k)
      (d := dst) (a := rIdx) (t := tIn)
      (by simpa [Data.set] using hlt) (by simpa [Data.set, hmem] using hfv)).mono
      (fun _ _ ⟨hz, hpk⟩ => ⟨by simpa [Data.set, hmem] using hz, hpk⟩) le_rfl)

/-- Load the trailing `[Lc, Lf, w]` triple from port `tIn` into `subLcReg`, `subLfReg`, and
`subWReg` without inspecting the CPU word width or touching the `r_ds` source registers. When
`loadLc = false`, leaves `Lc` unread and `subLcReg = 0`. -/
def loadInitParamsCode {ι : Type*} {σ : AddressSpaceSig ι} (tIn : ι) (r_ds qTab mScr : ℕ)
    (loadLc : Bool) : Code σ .standard (r_ds + subAuxCount qTab mScr) :=
  let rIdx := subBaseReg r_ds qTab mScr
  let rOne := subFrontierReg r_ds qTab mScr
  .seq (.op (.addressSpaceLen rIdx tIn)) <|
  .seq (.op (.const rOne 1)) <|
  .seq (decLoadPort tIn rIdx rOne (subWReg r_ds qTab mScr)) <|
  .seq (decLoadPort tIn rIdx rOne (subLfReg r_ds qTab mScr)) <|
  if loadLc then decLoadPort tIn rIdx rOne (subLcReg r_ds qTab mScr) else .skip

/-- `loadInitParamsCode` does not read the CPU word width. -/
theorem loadInitParamsCode_not_readsWidth {ι : Type*} {σ : AddressSpaceSig ι} (tIn : ι)
    (r_ds qTab mScr : ℕ) (loadLc : Bool) :
    ¬(loadInitParamsCode (σ := σ) tIn r_ds qTab mScr loadLc).ReadsWidth := by
  cases loadLc <;> simp [loadInitParamsCode, decLoadPort, Op.ReadsWidth]

/-- Execute `loadInitParamsCode` from `Data.init st` when `st tIn = appendWords inp [Lc, Lf, w]`,
leaving all address spaces unchanged, all registers `w`-fitting, all `r_ds` source registers `0`,
and `subLcReg = if loadLc then Lc else 0` (requiring `Fits w Lc` only when `loadLc = true`). -/
theorem loadInitParamsCode_execPeak {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {tIn : ι} {r_ds qTab mScr w Lc Lf : ℕ} {loadLc : Bool}
    {st : AddressSpaceStore ι} {inp : WordRAM.AddressSpace}
    (hin : st tIn = appendWords inp [Lc, Lf, w])
    (hfit : Fits w (inp.frontier + 3)) (hLc : loadLc = true → Fits w Lc) (hLf : Fits w Lf) :
    ∃ y : Data ι (r_ds + subAuxCount qTab mScr),
      CodeExecPeak (σ := σ) w (loadInitParamsCode tIn r_ds qTab mScr loadLc) (Data.init st)
        (fun z pk => z = y ∧ ∀ p, pk p = (st p).frontier) (if loadLc then 8 else 6) ∧
      y.addressSpaces = st ∧ (∀ i, Fits w (y.regs i)) ∧
      y.regs (subLcReg r_ds qTab mScr) = (if loadLc then Lc else 0) ∧
      y.regs (subLfReg r_ds qTab mScr) = Lf ∧
      y.regs (subWReg r_ds qTab mScr) = w ∧
      ∀ i : Fin r_ds, y.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0 := by
  set n := inp.frontier
  let rLc := subLcReg r_ds qTab mScr
  let rLf := subLfReg r_ds qTab mScr
  let rIdx := subBaseReg r_ds qTab mScr
  let rW := subWReg r_ds qTab mScr
  let rOne := subFrontierReg r_ds qTab mScr
  have hfr : (st tIn).frontier = n + 3 := by simp [hin, appendWords, n]
  have hfw : Fits w w := Nat.lt_two_pow_self
  let x1 := (Data.init (r := r_ds + subAuxCount qTab mScr) st).set rIdx (n + 3)
  let x2 := x1.set rOne 1
  let x3 := (x2.set rIdx (n + 2)).set rW w
  let x4 := (x3.set rIdx (n + 1)).set rLf Lf
  have e1 : ExecSame (σ := σ) w (.op (.addressSpaceLen rIdx tIn)) (Data.init st) x1 1 := by
    simpa only [x1, Data.init, hfr] using CodeExecPeak.addressSpaceLen (σ := σ)
      (B := .standard) (x := Data.init st) (d := rIdx) (t := tIn) (by simpa [Data.init, hfr])
  have e2 := CodeExecPeak.const (σ := σ) (B := .standard) (x := x1) (d := rOne) (by fits : Fits w 1)
  have e3 := decLoadPort_exec (σ := σ) (tIn := tIn) (x := x2) (rIdx := rIdx) (rOne := rOne)
    (dst := rW) (k := n + 2)
    (by simp [x2, x1, Data.set, rIdx, rOne, subBaseReg, subFrontierReg])
    (by simp [x2, Data.set]) (by simp [x2, x1, Data.set, Data.init, hfr]) (by fits)
    (by simp [x2, x1, Data.set, Data.init, hin, appendWords, n]) hfw
  have e4 := decLoadPort_exec (σ := σ) (tIn := tIn) (x := x3) (rIdx := rIdx) (rOne := rOne)
    (dst := rLf) (k := n + 1) (by simp [x3, Data.set, rIdx, rW, subBaseReg, subWReg])
    (by simp [x3, x2, Data.set, rIdx, rOne, rW, subBaseReg, subFrontierReg, subWReg])
    (by simp [x3, x2, x1, Data.set, Data.init, hfr]) (by fits)
    (by simp [x3, x2, x1, Data.set, Data.init, hin, appendWords, n]) hLf
  have hfit4 (i : _) : Fits w (x4.regs i) := by
    simp only [x4, x3, x2, x1, Data.set, Data.init, Function.update_apply]
    split_ifs <;> first | assumption | fits
  have hleft4 (i : Fin r_ds) : x4.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0 := by
    dsimp only [x4, x3, x2, x1, Data.set, Data.init, rLf, rIdx, rW, rOne, subLfReg, subBaseReg,
      subWReg, subFrontierReg]
    update_simp
  cases loadLc with
  | false =>
    exact ⟨x4, e1.seq_eq_same (fun _ => le_rfl) <| e2.seq_eq_same (fun _ => le_rfl) <|
        e3.seq_eq_same (fun _ => le_rfl) <| e4.seq_eq_same (fun _ => le_rfl)
          (.skip ⟨rfl, fun _ => rfl⟩), rfl, hfit4,
      by simp [x4, x3, x2, x1, Data.set, Data.init, rLf, rIdx, rW, rOne, subLcReg, subLfReg,
        subBaseReg, subWReg, subFrontierReg], by simp [x4, Data.set, rLf],
      by simp [x4, x3, Data.set, rLf, rIdx, rW, subLfReg, subBaseReg, subWReg], hleft4⟩
  | true =>
    let x5 := (x4.set rIdx n).set rLc Lc
    have e5 := decLoadPort_exec (σ := σ) (tIn := tIn) (x := x4) (rIdx := rIdx) (rOne := rOne)
      (dst := rLc) (k := n) (by simp [x4, Data.set, rIdx, rLf, subBaseReg, subLfReg])
      (by simp [x4, x3, x2, Data.set, rIdx, rOne, rW, rLf, subBaseReg, subFrontierReg, subWReg,
        subLfReg]) (by simp [x4, x3, x2, x1, Data.set, Data.init, hfr]) (by fits)
      (by simp [x4, x3, x2, x1, Data.set, Data.init, hin, appendWords, n]) (hLc rfl)
    exact ⟨x5, e1.seq_eq_same (fun _ => le_rfl) <| e2.seq_eq_same (fun _ => le_rfl) <|
        e3.seq_eq_same (fun _ => le_rfl) <| e4.seq_eq_same (fun _ => le_rfl) e5, rfl, fun i => by
        simp only [x5, Data.set, Function.update_apply]
        split_ifs <;> first | exact hfit4 i | exact hLc rfl | fits,
      by simp [x5, Data.set, rLc],
      by simp [x5, x4, Data.set, rLc, rLf, rIdx, subLcReg, subLfReg, subBaseReg],
      by simp [x5, x4, x3, Data.set, rLc, rLf, rIdx, rW, subLcReg, subLfReg, subBaseReg, subWReg],
      fun i => by
        dsimp only [x5, Data.set, rLc, rIdx, subLcReg, subBaseReg]
        update_simp
        exact hleft4 i⟩

private def storeEnvCode {ι : Type*} {σ : AddressSpaceSig ι} (tTab : ι)
    (hw : (σ tTab).canWrite = true) (r_ds qTab mScr : ℕ)
    (rAddr : Fin (r_ds + subAuxCount qTab mScr)) :
    (k : ℕ) → k ≤ 4 * qTab + 1 → Code σ .standard (r_ds + subAuxCount qTab mScr)
  | 0, _ => .skip
  | k + 1, hk =>
    .seq (storeEnvCode tTab hw r_ds qTab mScr rAddr k (Nat.le_of_succ_le hk))
      (.seq (.op (.const rAddr k))
        (.op (.store tTab hw rAddr (subEnvReg r_ds qTab mScr ⟨k, hk⟩))))

private theorem storeEnvCode_not_readsWidth {ι : Type*} {σ : AddressSpaceSig ι} (tTab : ι)
    (hw : (σ tTab).canWrite = true) (r_ds qTab mScr : ℕ)
    (rAddr : Fin (r_ds + subAuxCount qTab mScr)) (k : ℕ) (hk : k ≤ 4 * qTab + 1) :
    ¬(storeEnvCode tTab hw r_ds qTab mScr rAddr k hk).ReadsWidth := by
  induction k with
  | zero => simp [storeEnvCode]
  | succ _ ih => simp [storeEnvCode, Op.ReadsWidth, ih]

private theorem storeEnvCode_exec {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {tTab : ι} (hw : (σ tTab).canWrite = true) {r_ds qTab mScr w : ℕ}
    {rAddr : Fin (r_ds + subAuxCount qTab mScr)} (x : Data ι (r_ds + subAuxCount qTab mScr))
    (k : ℕ) (hk : k ≤ 4 * qTab + 1)
    (hne : ∀ u : Fin (4 * qTab + 1), subEnvReg r_ds qTab mScr u ≠ rAddr)
    (hfr : k ≤ (x.addressSpaces tTab).frontier) (hfit : Fits w (4 * qTab))
    (hval : ∀ u : Fin (4 * qTab + 1),
      Fits (x.addressSpaces tTab).width (x.regs (subEnvReg r_ds qTab mScr u))) :
    ∃ y, ExecSame (σ := σ) w (storeEnvCode tTab hw r_ds qTab mScr rAddr k hk) x y (2 * k) ∧
      (∀ p, p ≠ tTab → y.addressSpaces p = x.addressSpaces p) ∧
      (y.addressSpaces tTab).width = (x.addressSpaces tTab).width ∧
      (y.addressSpaces tTab).frontier = (x.addressSpaces tTab).frontier ∧
      (∀ a (ha : a < k), (y.addressSpaces tTab).mem a =
        x.regs (subEnvReg r_ds qTab mScr ⟨a, lt_of_lt_of_le ha hk⟩)) ∧
      (∀ a, k ≤ a → (y.addressSpaces tTab).mem a = (x.addressSpaces tTab).mem a) ∧
      (∀ reg, reg ≠ rAddr → y.regs reg = x.regs reg) := by
  induction k with
  | zero =>
    exact ⟨x, .skip ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl, rfl, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨y₁, hy₁, hne_p, hw₁, hf₁, hlt₁, hge₁, hreg₁⟩ :=
      ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hfr)
    let src := subEnvReg r_ds qTab mScr ⟨k, hk⟩
    have hsk : (y₁.set rAddr k).regs src = x.regs src := by
      rw [Data.set_regs, Function.update_of_ne (hne ⟨k, hk⟩), hreg₁ _ (hne ⟨k, hk⟩)]
    have hfr_eq := frontier_eq_of_port hf₁ hne_p
    let y₂ := (y₁.set rAddr k).write tTab k (x.regs src)
    have hst := CodeExecPeak.store (σ := σ) (B := .standard) (w := w) (x := y₁.set rAddr k)
      (t := tTab) (ht := hw) (a := rAddr) (s := src)
      (by simpa [Data.set, hf₁] using hfr)
      (by simpa only [Data.set_addressSpaces, hw₁, hsk] using hval ⟨k, hk⟩)
    have hstep : CodeExecPeak (σ := σ) w _ y₁
        (fun z pk => z = y₂ ∧ ∀ p, pk p = (x.addressSpaces p).frontier) 2 :=
      CodeExecPeak.seq_eq_same
        (CodeExecPeak.const (σ := σ) (B := .standard) (x := y₁) (d := rAddr)
          (hfit.of_le (Nat.le_of_succ_le_succ hk))) (fun _ => le_rfl)
        (hst.mono (fun _ _ ⟨hz, hpk⟩ => ⟨by
          rw [hz, hsk]
          simp [y₂, Data.set],
          fun p => (hpk p).trans (hfr_eq p)⟩) le_rfl)
    refine ⟨y₂, (CodeExecPeak.seq_eq_same hy₁ (fun p => (hfr_eq p).ge) hstep).mono_bound
        (by omega),
      fun p hp => (Data.write_addressSpaces_ne _ hp _ _).trans (hne_p p hp),
      (Data.write_width ..).trans hw₁, (Data.write_frontier ..).trans hf₁,
      fun a ha => ?_, fun a ha => ?_, fun reg hreg => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
      · update_simp [Data.write_mem_self, Data.set] using hlt₁ a hlt
      · simp [y₂, src]
    · simpa [y₂, Data.set, Function.update_of_ne (show a ≠ k by omega)] using hge₁ a (by omega)
    · simpa [y₂, Data.set, Function.update_of_ne hreg] using hreg₁ reg hreg

private def initGrowStep {ι : Type*} {σ : AddressSpaceSig ι} (rm : ResizeMode) (tTab : ι)
    (ht : σ tTab = .readWrite rm) (r_ds qTab mScr : ℕ) (hm7 : 7 ≤ mScr) :
    Code σ .standard (r_ds + subAuxCount qTab mScr) :=
  let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
  match rm, ht with
  | .full, ht =>
    .seq (.op (stdBin .add (s 2) (s 0) (subFrontierReg r_ds qTab mScr)))
      (.seq (.op (stdBin .add (s 2) (subBaseReg r_ds qTab mScr) (s 2)))
        ((growCode tTab (congrArg AddressSpaceMode.canGrow ht)
          (s 2) (s 0) (s 3) (s 4) (s 6)).mapSimulates .exactStandard))
  | .fixed, _ => .skip

private def initHeaderStep {ι : Type*} {σ : AddressSpaceSig ι} (rm : ResizeMode) (tTab : ι)
    (hw : (σ tTab).canWrite = true) (r_ds qTab mScr : ℕ) (hm7 : 7 ≤ mScr) :
    Code σ .standard (r_ds + subAuxCount qTab mScr) :=
  let rLen := subLcReg r_ds qTab mScr
  let rEnd := subEnvReg r_ds qTab mScr (Fin.natAdd (4 * qTab) 0)
  let setLen : Code σ .standard _ := match rm with
    | .full => .op (.copy rLen rEnd)
    | .fixed => .op (stdBin .add rLen rEnd (subFrontierReg r_ds qTab mScr))
  .seq setLen (storeEnvCode tTab hw r_ds qTab mScr (subScrReg r_ds qTab mScr hm7 0)
    (hdrW qTab) le_rfl)

private def initShrinkStep {ι : Type*} {σ : AddressSpaceSig ι} (rm : ResizeMode) (tTab : ι)
    (ht : σ tTab = .readWrite rm) (r_ds qTab mScr : ℕ) (hm7 : 7 ≤ mScr) :
    Code σ .standard (r_ds + subAuxCount qTab mScr) :=
  let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
  match rm, ht with
  | .full, ht =>
    (shrinkCode tTab (congrArg AddressSpaceMode.canShrink ht)
      (subFrontierReg r_ds qTab mScr) (s 0) (s 1)).mapSimulates .exactStandard
  | .fixed, _ => .skip

/-- Instruction-count bound for `buildTableCode` in resize mode `rm`. -/
@[expose] def buildTableTime (rm : ResizeMode) {qTab : ℕ} (B : BankSpec qTab)
    (mScr Lc Lf : ℕ) : ℕ :=
  B.buildTime Lc Lf + bankSpanTime qTab + 2 * hdrW qTab + subAuxCount qTab mScr + 1 +
    match rm with
    | .full => 4 * (hdrW qTab + B.extraWords Lc Lf) + 4 * B.scrWords Lc Lf + 11
    | .fixed => 0

/-- Build a Four-Russians table bank and its `hdrW qTab`-word environment header at the front of
writable port `tTab` (`σ tTab = .readWrite rm`). Expects `(Lc, Lf, w)` in
`(subLcReg, subLfReg, subWReg)` and zeroed source registers, grows and shrinks evaluation scratch
in `.full` mode (or writes into the pre-allocated zeroed prefix in `.fixed` mode), stores
`tableLen rm B Lc Lf` in `subLcReg`, and clears registers `[r_ds + 1, r_ds + subAuxCount)` to `0`.
-/
def buildTableCode {ι : Type*} {σ : AddressSpaceSig ι} (rm : ResizeMode) (tTab : ι)
    (ht : σ tTab = .readWrite rm) (r_ds : ℕ) {qTab : ℕ} (B : BankSpec qTab)
    (mScr : ℕ) (hmB : B.buildScr ≤ mScr) :
    Code σ .standard (r_ds + subAuxCount qTab mScr) :=
  let hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  let hw : (σ tTab).canWrite = true := congrArg AddressSpaceMode.canWrite ht
  let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
  let scr5 : Fin 5 → Fin (r_ds + subAuxCount qTab mScr) := fun j => s ⟨j.val + 2, by omega⟩
  let rBase := subBaseReg r_ds qTab mScr
  .seq (.op (.const rBase (hdrW qTab))) <|
  .seq (Code.ofCodeRegOnly
      (bankSpanCode B (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (s 0)
        (subFrontierReg r_ds qTab mScr) scr5)) <|
  .seq (initGrowStep rm tTab ht r_ds qTab mScr hm7) <|
  .seq (Code.ofCode tTab hw
      (buildBankCode B (subEnvReg r_ds qTab mScr) rBase (subLcReg r_ds qTab mScr)
        (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr) (subScrReg r_ds qTab mScr hmB))) <|
  .seq (initHeaderStep rm tTab hw r_ds qTab mScr hm7) <|
  .seq (initShrinkStep rm tTab ht r_ds qTab mScr hm7) <|
  Code.ofCodeRegOnly
    (clearRangeCode (r_ds + 1) (subAuxCount qTab mScr - 1) (subAuxTail_eq r_ds qTab mScr).le)

/-- `buildTableCode` does not read the CPU word width. -/
theorem buildTableCode_not_readsWidth {ι : Type*} {σ : AddressSpaceSig ι} (rm : ResizeMode)
    (tTab : ι) (ht : σ tTab = .readWrite rm) (r_ds : ℕ) {qTab : ℕ} (B : BankSpec qTab)
    (mScr : ℕ) (hmB : B.buildScr ≤ mScr) :
    ¬(buildTableCode rm tTab ht r_ds B mScr hmB).ReadsWidth := by
  let hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  let hw : (σ tTab).canWrite = true := congrArg AddressSpaceMode.canWrite ht
  have hgz : ¬(initGrowStep rm tTab ht r_ds qTab mScr hm7).ReadsWidth := by
    cases rm with
    | fixed => simp [initGrowStep]
    | full =>
      simp only [initGrowStep, Code.readsWidth_seq, Code.readsWidth_op, Op.ReadsWidth,
        reduceCtorEq, false_or]
      exact fun h =>
        growCode_not_readsWidth _ _ _ _ _ _ _ (Code.readsWidth_of_mapSimulates _ h)
  have hhd : ¬(initHeaderStep rm tTab hw r_ds qTab mScr hm7).ReadsWidth := by
    cases rm <;> simp [initHeaderStep, Op.ReadsWidth, hdrW, storeEnvCode_not_readsWidth]
  have hsh : ¬(initShrinkStep rm tTab ht r_ds qTab mScr hm7).ReadsWidth := by
    cases rm with
    | fixed => simp [initShrinkStep]
    | full => exact fun h =>
        shrinkCode_not_readsWidth _ _ _ _ _ (Code.readsWidth_of_mapSimulates _ h)
  simp only [buildTableCode, Code.readsWidth_seq, Code.readsWidth_op, Op.ReadsWidth, not_or]
  exact ⟨not_false,
    mt (Code.readsWidth_ofCodeRegOnly _).mp (bankSpanCode_not_readsWidth _ _ _ _ _ _),
    hgz, mt (Code.readsWidth_ofCode _ _ _).mp (buildBankCode_not_readsWidth _ _ _ _ _ _ _),
    hhd, hsh, mt (Code.readsWidth_ofCodeRegOnly _).mp (clearRangeCode_not_readsWidth _ _ _)⟩

private structure InitFrame {ι : Type*} {r_ds qTab mScr : ℕ} (w Lc Lf : ℕ)
    (x : Data ι (r_ds + subAuxCount qTab mScr)) : Prop where
  regs_fit : ∀ i, Fits w (x.regs i)
  base_eq : x.regs (subBaseReg r_ds qTab mScr) = hdrW qTab
  lc_eq : x.regs (subLcReg r_ds qTab mScr) = Lc
  lf_eq : x.regs (subLfReg r_ds qTab mScr) = Lf
  w_eq : x.regs (subWReg r_ds qTab mScr) = w
  left_eq : ∀ i : Fin r_ds, x.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0

private theorem InitFrame.of_pres {ι : Type*} {r_ds qTab mScr w Lc Lf : ℕ}
    {x y : Data ι (r_ds + subAuxCount qTab mScr)} (h : InitFrame w Lc Lf x)
    (hfit : ∀ i, Fits w (y.regs i))
    (hp : ∀ reg : Fin (r_ds + subAuxCount qTab mScr),
      reg.val < r_ds + 4 → y.regs reg = x.regs reg) :
    InitFrame w Lc Lf y :=
  ⟨hfit, (hp _ (Nat.add_lt_add_left (by decide) _)).trans h.base_eq,
    (hp _ (Nat.lt_add_of_pos_right (by decide))).trans h.lc_eq,
    (hp _ (Nat.add_lt_add_left (by decide) _)).trans h.lf_eq,
    (hp _ (Nat.add_lt_add_left (by decide) _)).trans h.w_eq,
    fun i => (hp _ (Nat.lt_add_right 4 i.isLt)).trans (h.left_eq i)⟩

private theorem fits_one_of_hdrW {w qTab k : ℕ} (h : Fits w (hdrW qTab + k)) : Fits w 1 :=
  h.of_le (le_trans (Nat.le_add_left 1 (4 * qTab)) (Nat.le_add_right _ _))

section InitExec

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {rm : ResizeMode} {tTab : ι}
  {r_ds qTab mScr w tabWidth initFr Lc Lf : ℕ}

private theorem initGrowStep_exec (ht : σ tTab = .readWrite rm) (B : BankSpec qTab)
    (hm7 : 7 ≤ mScr) {x : Data ι (r_ds + subAuxCount qTab mScr)} (hfr : InitFrame w Lc Lf x)
    (htab₀ : x.addressSpaces tTab =
      ⟨tabWidth, match (generalizing := false) rm with
        | .full => initFr | .fixed => tableLen .fixed B Lc Lf + initFr, fun _ => 0⟩)
    (hs0 : x.regs (subScrReg r_ds qTab mScr hm7 0) = B.tableWords Lc Lf)
    (hrFr : x.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf)
    (hfit : Fits w (match (generalizing := false) rm with
      | .full => initFr + (hdrW qTab + B.extraWords Lc Lf)
      | .fixed => hdrW qTab + B.extraWords Lc Lf)) :
    ∃ y, CodeExecPeak (σ := σ) w (initGrowStep rm tTab ht r_ds qTab mScr hm7) x
        (fun z pk => z = y ∧ ∀ p, pk p ≤ (y.addressSpaces p).frontier)
        (match (generalizing := false) rm with
          | .full => 4 * (hdrW qTab + B.extraWords Lc Lf) + 7 | .fixed => 0) ∧
      y.addressSpaces = Function.update x.addressSpaces tTab
        ⟨tabWidth, initFr + (hdrW qTab + B.extraWords Lc Lf), fun _ => 0⟩ ∧
      InitFrame w Lc Lf y ∧ y.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf := by
  cases rm with
  | fixed =>
    refine ⟨x, .skip ⟨rfl, fun _ => le_rfl⟩, funext fun p => ?_, hfr, hrFr⟩
    by_cases hp : p = tTab
    · simp [hp, htab₀, tableLen, Nat.add_comm]
    · simp [Function.update_of_ne hp]
  | full =>
    dsimp only at hfit htab₀ ⊢
    let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
    let tot := hdrW qTab + B.extraWords Lc Lf
    have hfit_tot : Fits w tot := hfit.of_le (Nat.le_add_left _ _)
    have h1 : Fits w 1 := fits_one_of_hdrW hfit_tot
    let x1 := x.set (s 2) (B.extraWords Lc Lf)
    let x2 := x1.set (s 2) tot
    have e1 := execPeak_stdBin (σ := σ) (x := x) (f := .add) (d := s 2) (i := s 0)
      (j := subFrontierReg r_ds qTab mScr) (v := B.extraWords Lc Lf)
      (by simp [s, hs0, hrFr, BankSpec.extraWords]) (hfit_tot.of_le (Nat.le_add_left _ _))
    have hb_ne : subBaseReg r_ds qTab mScr ≠ s 2 :=
      sub_lt5_ne_scr hm7 (Nat.add_lt_add_left (by decide) r_ds) 2
    have e2 := execPeak_stdBin (σ := σ) (x := x1) (f := .add) (d := s 2)
      (i := subBaseReg r_ds qTab mScr) (j := s 2) (v := tot)
      (by simp [x1, Data.set, Function.update_of_ne hb_ne, hfr.base_eq, tot]) hfit_tot
    have hd : [s 2, s 0, s 3, s 4, s 6].Nodup :=
      (by decide : ([2, 0, 3, 4, 6] : List (Fin 7)).Nodup).map (subScrReg_inj hm7)
    have e3 := (growCode_exec (σ := σ) (t := tTab) (hg := congrArg AddressSpaceMode.canGrow ht)
      (x := x2) (fun _ _ => by simp [x2, x1, Data.set, htab₀]) hd h1
      (by simpa [x2, x1, Data.set, htab₀, tot] using hfit)).mapSimulates .exactStandard
    rw [show x2.regs (s 2) = tot from Function.update_self ..] at e3
    let y := growPost tTab (s 2) (s 0) (s 3) (s 4) (s 6) x2
    have hpres {reg : Fin (r_ds + subAuxCount qTab mScr)} (hlt : reg.val < r_ds + 5) :
        y.regs reg = x.regs reg := by
      have hn (k : Fin 7) : reg ≠ s k := sub_lt5_ne_scr hm7 hlt k
      dsimp only [y, growPost, x2, x1, Data.set]
      update_simp [hn]
    have hy_fit (i) : Fits w (y.regs i) := by
      simp only [y, growPost, x2, x1, Data.set, htab₀, Function.update_apply]
      split_ifs <;> first | exact hfr.regs_fit _ | fits
    exact ⟨y, CodeExecPeak.mono_bound (CodeExecPeak.seq_eq_same e1 (fun _ => le_rfl) <|
        CodeExecPeak.seq_eq_same e2 (fun _ => le_rfl) <|
        e3.mono (fun _ _ ⟨hz, hpk⟩ => ⟨hz, fun p => (hpk p).le⟩) le_rfl) (by omega),
      by simp [y, growPost, x2, x1, Data.set, htab₀, tot],
      hfr.of_pres hy_fit (fun _ h => hpres (Nat.lt_succ_of_lt h)),
      (hpres (Nat.add_lt_add_left (by decide) r_ds)).trans hrFr⟩

private theorem initBuild_exec (hw : (σ tTab).canWrite = true) (B : BankSpec qTab)
    (hmB : B.buildScr ≤ mScr) {x : Data ι (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hwid : w ≤ tabWidth) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfit_ext : Fits w (hdrW qTab + B.extraWords Lc Lf)) (hfr : InitFrame w Lc Lf x)
    (htab₀ : x.addressSpaces tTab =
      ⟨tabWidth, initFr + (hdrW qTab + B.extraWords Lc Lf), fun _ => 0⟩)
    (hrFr : x.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf) :
    ∃ y, ExecSame (σ := σ) w
        (Code.ofCode tTab hw (buildBankCode B (subEnvReg r_ds qTab mScr)
          (subBaseReg r_ds qTab mScr) (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr)
          (subWReg r_ds qTab mScr) (subScrReg r_ds qTab mScr hmB))) x y (B.buildTime Lc Lf) ∧
      (∀ p, p ≠ tTab → y.addressSpaces p = x.addressSpaces p) ∧
      (y.addressSpaces tTab).width = tabWidth ∧
      (y.addressSpaces tTab).frontier = initFr + (hdrW qTab + B.extraWords Lc Lf) ∧
      y.regs ∘ subEnvReg r_ds qTab mScr = (B.bank (hdrW qTab) w Lc Lf).env ∧
      (B.bank (hdrW qTab) w Lc Lf).Rep (y.addressSpaces tTab).mem ∧
      (∀ a, Fits w ((y.addressSpaces tTab).mem a)) ∧
      (∀ a, hdrW qTab + B.tableWords Lc Lf ≤ a → (y.addressSpaces tTab).mem a = 0) ∧
      y.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf ∧
      ∀ i : Fin r_ds, y.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0 := by
  obtain ⟨yb, hyb, henv, hrep, hzb, houtb, _, _, _, _, hpresb⟩ :=
    buildBankCode_sub_execBounded B hmB (x := x.toWordRAMData tTab) hw0 hfit_ext hprog
      hfr.base_eq hfr.lc_eq hfr.lf_eq hfr.w_eq
      (fun _ _ _ => by simp [Data.toWordRAMData, htab₀])
  have hyb_bd := hyb.bounded ⟨hfr.regs_fit, fun _ => by simp [Data.toWordRAMData, htab₀]⟩
  have hp {reg : Fin (r_ds + subAuxCount qTab mScr)} (hr : reg.val < r_ds + 5) :
      yb.regs reg = x.regs reg :=
    hpresb reg (fun u => (sub_lt5_ne_env hr u).symm) (fun j => (sub_lt5_ne_scr hmB hr j).symm)
  refine ⟨x.embedWordRAM tTab yb,
    CodeExecPeak.of_execBounded (σ := σ) (t := tTab) hw
      (fun _ => by simp [htab₀, hwid]) (by simp [htab₀])
      (fun _ => hfr.regs_fit) (fun _ _ => by simp [htab₀]) hyb,
    fun p hne => Data.embedWordRAM_addressSpaces_ne hne x yb,
    by simp [htab₀], by simp [htab₀], henv,
    by simpa using hrep, fun a => by simpa using hyb_bd.2 a, fun a ha => ?_,
    (hp (Nat.add_lt_add_left (by decide) r_ds)).trans hrFr,
    fun i => (hp (Nat.lt_add_right 5 i.isLt)).trans (hfr.left_eq i)⟩
  simp only [Data.embedWordRAM_addressSpaces_self]
  by_cases hlt' : a < hdrW qTab + B.extraWords Lc Lf
  · exact hzb a ha hlt'
  · simpa [Data.toWordRAMData, htab₀] using houtb a (Or.inr (Nat.not_lt.mp hlt'))

private theorem initHeaderStep_exec (hw : (σ tTab).canWrite = true) (B : BankSpec qTab)
    (hm7 : 7 ≤ mScr) {x : Data ι (r_ds + subAuxCount qTab mScr)}
    (hfit_ext : Fits w (hdrW qTab + B.extraWords Lc Lf))
    (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (hwid : w ≤ (x.addressSpaces tTab).width)
    (hfr : hdrW qTab ≤ (x.addressSpaces tTab).frontier)
    (henv : x.regs ∘ subEnvReg r_ds qTab mScr = (B.bank (hdrW qTab) w Lc Lf).env)
    (hrep : (B.bank (hdrW qTab) w Lc Lf).Rep (x.addressSpaces tTab).mem)
    (hmem_fit : ∀ a, Fits w ((x.addressSpaces tTab).mem a))
    (hzero : ∀ a, hdrW qTab + B.tableWords Lc Lf ≤ a → (x.addressSpaces tTab).mem a = 0)
    (hrFr : x.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf)
    (hleft : ∀ i : Fin r_ds, x.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0) :
    ∃ y, ExecSame (σ := σ) w (initHeaderStep rm tTab hw r_ds qTab mScr hm7) x y
          (1 + 2 * hdrW qTab) ∧
      (∀ p, p ≠ tTab → y.addressSpaces p = x.addressSpaces p) ∧
      (y.addressSpaces tTab).width = (x.addressSpaces tTab).width ∧
      (y.addressSpaces tTab).frontier = (x.addressSpaces tTab).frontier ∧
      TableBankRep w (B.bank (hdrW qTab) w Lc Lf)
        ⟨(x.addressSpaces tTab).width, tableLen rm B Lc Lf, (y.addressSpaces tTab).mem⟩ ∧
      (∀ a, hdrW qTab + B.tableWords Lc Lf ≤ a → (y.addressSpaces tTab).mem a = 0) ∧
      y.regs (subLcReg r_ds qTab mScr) = tableLen rm B Lc Lf ∧
      y.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf ∧
      ∀ i : Fin r_ds, y.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0 := by
  let rLen := subLcReg r_ds qTab mScr
  let s0 := subScrReg r_ds qTab mScr hm7 0
  let rEnd := subEnvReg r_ds qTab mScr (Fin.natAdd (4 * qTab) 0)
  let len := tableLen rm B Lc Lf
  have ⟨htw_le, hlen_le⟩ :
      hdrW qTab + B.tableWords Lc Lf ≤ len ∧ len ≤ hdrW qTab + B.extraWords Lc Lf := by
    cases rm <;> dsimp [len, tableLen, BankSpec.extraWords] <;> omega
  have hok := B.bank_ok (hdrW qTab) w Lc Lf (hfit_ext.of_le (htw_le.trans hlen_le))
    (fun t => (hcap t).le)
  have hfit4 : Fits w (4 * qTab) :=
    hfit_ext.of_le (le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
  have hrEnd : x.regs rEnd = hdrW qTab + B.tableWords Lc Lf :=
    (congrFun henv (Fin.natAdd (4 * qTab) 0)).trans (TableBank.env_end _)
  have esl : ExecSame (σ := σ) w (match rm with
      | .full => .op (.copy rLen rEnd)
      | .fixed => .op (stdBin .add rLen rEnd (subFrontierReg r_ds qTab mScr)))
      x (x.set rLen len) 1 := by
    cases rm with
    | full =>
      simpa [rLen, len, tableLen, hrEnd] using
        CodeExecPeak.copy (σ := σ) (B := .standard) (x := x) (d := rLen) (s := rEnd)
    | fixed =>
      exact execPeak_stdBin (f := .add) (v := len)
        (by simp [hrEnd, hrFr, len, tableLen, BankSpec.extraWords, Nat.add_assoc]) hfit_ext
  have hsrc_env (u : Fin (4 * qTab + 1)) :
      (x.set rLen len).regs (subEnvReg r_ds qTab mScr u) =
        (B.bank (hdrW qTab) w Lc Lf).env u := by
    have hne : subEnvReg r_ds qTab mScr u ≠ rLen :=
      (sub_lt5_ne_env (Nat.lt_add_of_pos_right (by decide)) u).symm
    simpa only [Data.set, Function.update_of_ne hne, Function.comp_apply] using congrFun henv u
  have henv_fit (u : Fin (4 * qTab + 1)) :
      Fits w ((x.set rLen len).regs (subEnvReg r_ds qTab mScr u)) :=
    hsrc_env u ▸ (B.bank (hdrW qTab) w Lc Lf).env_bounded hok u
  obtain ⟨y, eh, hne_p, hwy, hfy, hlty, hgey, hregy⟩ :=
    storeEnvCode_exec (σ := σ) hw (w := w) (rAddr := s0) (x.set rLen len) (hdrW qTab) le_rfl
      (fun u => (subScr_ne_env hm7 0 u).symm) hfr hfit4 (fun u => (henv_fit u).mono hwid)
  have hmf (a : ℕ) : Fits w ((y.addressSpaces tTab).mem a) :=
    if ha : a < hdrW qTab then hlty a ha ▸ henv_fit ⟨a, ha⟩
    else hgey a (Nat.not_lt.mp ha) ▸ hmem_fit a
  have hz (a : ℕ) (ha : hdrW qTab + B.tableWords Lc Lf ≤ a) : (y.addressSpaces tTab).mem a = 0 :=
    (hgey a (le_trans (Nat.le_add_right _ _) ha)).trans (hzero a ha)
  have hreg_lt5 {reg : Fin (r_ds + subAuxCount qTab mScr)} (hr : reg.val < r_ds + 5) :
      y.regs reg = (x.set rLen len).regs reg :=
    hregy reg (sub_lt5_ne_scr hm7 hr 0)
  refine ⟨y, CodeExecPeak.seq_eq_same esl (fun _ => le_rfl) eh, hne_p, hwy, hfy,
    ⟨⟨fun a _ => (hmf a).mono hwid, fun a ha => hz a (htw_le.trans ha)⟩,
      (Nat.le_add_right _ _).trans htw_le, hfit4, htw_le, hok,
      fun u => (hlty u.val u.isLt).trans (hsrc_env u),
      bank_rep_preserves_outside hrep fun a ha1 _ => hgey a ha1, fun a _ => hmf a⟩,
    hz, (hreg_lt5 (Nat.lt_add_of_pos_right (by decide))).trans (Function.update_self ..),
    by
      rw [hreg_lt5 (Nat.add_lt_add_left (by decide) r_ds)]
      simpa [Data.set, rLen, subFrontierReg, subLcReg] using hrFr,
    fun i => by
      rw [hreg_lt5 (Nat.lt_add_right 5 i.isLt), Data.set_regs,
        Function.update_of_ne (Fin.ne_of_val_ne i.isLt.ne)]
      exact hleft i⟩

private theorem initShrinkStep_exec (ht : σ tTab = .readWrite rm) (B : BankSpec qTab)
    (hm7 : 7 ≤ mScr) {x : Data ι (r_ds + subAuxCount qTab mScr)} {st₀ : AddressSpaceStore ι}
    (hfit_ext : Fits w (hdrW qTab + B.extraWords Lc Lf))
    (hne_p : ∀ p, p ≠ tTab → x.addressSpaces p = st₀ p)
    (hwid : (x.addressSpaces tTab).width = tabWidth)
    (hfr : (x.addressSpaces tTab).frontier = initFr + (hdrW qTab + B.extraWords Lc Lf))
    (hzero : ∀ a, hdrW qTab + B.tableWords Lc Lf ≤ a → (x.addressSpaces tTab).mem a = 0)
    (hrFr : x.regs (subFrontierReg r_ds qTab mScr) = B.scrWords Lc Lf) :
    ∃ y, ExecSame (σ := σ) w (initShrinkStep rm tTab ht r_ds qTab mScr hm7) x y
        (match (generalizing := false) rm with | .full => 4 * B.scrWords Lc Lf + 4 | .fixed => 0) ∧
      y.addressSpaces = Function.update st₀ tTab
        (prependBank (fun j : Fin (tableLen rm B Lc Lf) => (x.addressSpaces tTab).mem j.val)
          ⟨tabWidth, initFr, fun _ => 0⟩) ∧
      ∀ reg : Fin (r_ds + subAuxCount qTab mScr), reg.val < r_ds + 1 → y.regs reg = x.regs reg := by
  have hmem_ins (len : ℕ) (hlen : hdrW qTab + B.tableWords Lc Lf ≤ len) :
      (x.addressSpaces tTab).mem =
        prependMem (fun j : Fin len => (x.addressSpaces tTab).mem j.val) (fun _ => 0) := by
    funext a
    dsimp only [prependMem]
    split_ifs with ha
    · rfl
    · exact hzero a (hlen.trans (Nat.not_lt.mp ha))
  cases rm with
  | fixed =>
    refine ⟨x, .skip ⟨rfl, fun _ => rfl⟩, funext fun p => ?_, fun _ _ => rfl⟩
    by_cases hp : p = tTab
    · subst hp
      rw [Function.update_self]
      exact WordRAM.AddressSpace.ext hwid hfr
        (hmem_ins _ (Nat.add_le_add_left (Nat.le_add_right _ _) _))
    · simp [Function.update_of_ne hp, hne_p p hp]
  | full =>
    let s (k : Fin 7) := subScrReg r_ds qTab mScr hm7 k
    let rFr := subFrontierReg r_ds qTab mScr
    have hd : [rFr, s 0, s 1].Nodup := List.nodup_cons.mpr ⟨by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h) <;> exact sub_lt5_ne_scr hm7 (Nat.add_lt_add_left (by decide) r_ds) _ h,
      (by decide : ([0, 1] : List (Fin 7)).Nodup).map (subScrReg_inj hm7)⟩
    have hscr_le : B.scrWords Lc Lf ≤ (x.addressSpaces tTab).frontier := by
      rw [hfr]
      dsimp only [BankSpec.extraWords]
      omega
    have es := (shrinkCode_exec (σ := σ) (t := tTab) (hs := congrArg AddressSpaceMode.canShrink ht)
      (x := x) hd (fits_one_of_hdrW hfit_ext)
      (hrFr ▸ hfit_ext.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
      (hrFr ▸ hscr_le)).mapSimulates .exactStandard
    rw [hrFr] at es
    refine ⟨shrinkPost tTab rFr (s 0) (s 1) x, es, funext fun p => ?_, fun reg hreg => ?_⟩
    · by_cases hp : p = tTab
      · subst hp
        have hfr' : initFr + (hdrW qTab + B.extraWords Lc Lf) - B.scrWords Lc Lf =
            initFr + (hdrW qTab + B.tableWords Lc Lf) := by
          dsimp only [BankSpec.extraWords]
          omega
        simp only [shrinkPost, Function.update_self, prependBank, tableLen, rFr, hwid, hfr, hrFr,
          hfr']
        refine WordRAM.AddressSpace.ext rfl rfl (funext fun a => ?_)
        refine Eq.trans ?_ (congrFun (hmem_ins _ le_rfl) a)
        simp only [clear]
        split_ifs with ha
        · exact (hzero a (by omega)).symm
        · rfl
      · simp [shrinkPost, Function.update_of_ne hp, hne_p p hp]
    · have hn (k : Fin 7) : reg ≠ s k := sub_lt5_ne_scr hm7 (by omega) k
      dsimp only [shrinkPost]
      update_simp [hn]

end InitExec

/-- Execute `buildTableCode` in either `ResizeMode` from any state with `w`-fitting registers,
zeroed `r_ds` source registers, `(Lc, Lf, w)` in `(subLcReg, subLfReg, subWReg)`, and a zero-filled
port `tTab` of cell width `tabWidth ≥ w` and frontier `initFr` (`.full`) or
`tableLen .fixed B Lc Lf + initFr` (`.fixed`). Returns a bounded table bank `tab` of width
`tabWidth` and frontier `tableLen rm B Lc Lf` prepended ahead of `⟨tabWidth, initFr, fun _ => 0⟩`
on `tTab`, leaves `tableLen rm B Lc Lf` in `subLcReg` and `0` in every other register, leaves all
other ports unchanged, and attains exact peak `initFr + (hdrW qTab + B.extraWords Lc Lf)` on `tTab`.
-/
theorem buildTableCode_execPeak {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {rm : ResizeMode} {tTab : ι} (ht : σ tTab = .readWrite rm)
    {r_ds qTab mScr w tabWidth initFr Lc Lf : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    {x₀ : Data ι (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hwid : w ≤ tabWidth) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfit : Fits w (match (generalizing := false) rm with
      | .full => initFr + (hdrW qTab + B.extraWords Lc Lf)
      | .fixed => hdrW qTab + B.extraWords Lc Lf))
    (hregs : ∀ i, Fits w (x₀.regs i))
    (htab₀ : x₀.addressSpaces tTab =
      ⟨tabWidth, match (generalizing := false) rm with
        | .full => initFr | .fixed => tableLen .fixed B Lc Lf + initFr, fun _ => 0⟩)
    (hleft : ∀ i : Fin r_ds, x₀.regs (Fin.castAdd (subAuxCount qTab mScr) i) = 0)
    (hLc : x₀.regs (subLcReg r_ds qTab mScr) = Lc)
    (hLf : x₀.regs (subLfReg r_ds qTab mScr) = Lf)
    (hW : x₀.regs (subWReg r_ds qTab mScr) = w) :
    ∃ tab : WordRAM.AddressSpace,
      tab.width = tabWidth ∧
      tab.frontier = tableLen rm B Lc Lf ∧
      TableBankRep w (B.bank (hdrW qTab) w Lc Lf) tab ∧
      CodeExecPeak (σ := σ) w (buildTableCode rm tTab ht r_ds B mScr hmB) x₀
        (fun z pk =>
          z = (Data.init (Function.update x₀.addressSpaces tTab
            (prependBank (fun j : Fin (tableLen rm B Lc Lf) => tab.mem j.val)
              ⟨tabWidth, initFr, fun _ => 0⟩))).set
            (subLcReg r_ds qTab mScr) (tableLen rm B Lc Lf) ∧
          ∀ p, pk p = if p = tTab then initFr + (hdrW qTab + B.extraWords Lc Lf)
            else (x₀.addressSpaces p).frontier)
        (buildTableTime rm B mScr Lc Lf) := by
  let hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  let hw : (σ tTab).canWrite = true := congrArg AddressSpaceMode.canWrite ht
  have hfit_ext : Fits w (hdrW qTab + B.extraWords Lc Lf) := by
    cases rm <;> dsimp only at hfit <;> fits
  have hcap := B.cMax_mul_cap_add_one_lt_of_fits_scr
    (hfit_ext.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  have hfit_hdr : Fits w (hdrW qTab) := by fits
  let x1 := x₀.set (subBaseReg r_ds qTab mScr) (hdrW qTab)
  have hfr1 : InitFrame w Lc Lf x1 := ⟨fun i => by
      by_cases hi : i = subBaseReg r_ds qTab mScr <;> simp [x1, Data.set, hi, hfit_hdr, hregs i],
    Function.update_self .., by simpa [x1, Data.set, subLcReg, subBaseReg] using hLc,
    by simpa [x1, Data.set, subLfReg, subBaseReg] using hLf,
    by simpa [x1, Data.set, subWReg, subBaseReg] using hW, fun i => by
      simp [x1, Data.set, Fin.ext_iff, subBaseReg, (Nat.lt_add_right 2 i.isLt).ne, hleft i]⟩
  obtain ⟨ys, hys, _, hysT, hysS, hysp⟩ := bankSpanCode_execWithin B
    (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (subScrReg r_ds qTab mScr hm7 0)
    (subFrontierReg r_ds qTab mScr) (fun j => subScrReg r_ds qTab mScr hm7 ⟨j.val + 2, by omega⟩)
    (bankSpan_regs_inj hm7 _ (Or.inl rfl)) (x := ⟨x1.regs, fun _ => 0⟩) hfr1.lc_eq hfr1.lf_eq
    hw0 hcap (hfit_ext.of_le ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))
  have hfr2 : InitFrame w Lc Lf ⟨ys.regs, x1.addressSpaces⟩ :=
    hfr1.of_pres (hys.bounded ⟨hfr1.regs_fit, fun _ => fits_zero w⟩).1 fun reg hr =>
      hysp reg (sub_lt5_ne_scr hm7 (by omega) 0) (Fin.ne_of_val_ne (Nat.ne_of_lt hr))
        (fun j => (sub_lt5_ne_scr hm7 (by omega) ⟨j.val + 2, by omega⟩).symm)
  obtain ⟨x3, eg, has3, hfr3, hrFr3⟩ :=
    initGrowStep_exec (initFr := initFr) ht B hm7 hfr2 htab₀ hysT hysS hfit
  obtain ⟨x4, eb, hne4, hw4, hf4, henv4, hrep4, hmf4, hz4, hrFr4, hleft4⟩ :=
    initBuild_exec (initFr := initFr) hw B hmB hw0 hwid hprog hfit_ext hfr3 (by simp [has3]) hrFr3
  obtain ⟨x5, eh, hne5, hw5, hf5, htab, hz5, hlen5, hrFr5, hleft5⟩ :=
    initHeaderStep_exec (rm := rm) hw B hm7 hfit_ext hcap (hw4.symm ▸ hwid)
      (hf4 ▸ (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)) henv4 hrep4 hmf4 hz4 hrFr4 hleft4
  have hne5' (p : ι) (hp : p ≠ tTab) : x5.addressSpaces p = x₀.addressSpaces p :=
    (hne5 p hp).trans ((hne4 p hp).trans (by simp [has3, Function.update_of_ne hp, x1, Data.set]))
  obtain ⟨x6, esh, has6, hp6⟩ := initShrinkStep_exec ht B hm7 (st₀ := x₀.addressSpaces)
    hfit_ext hne5' (hw5.trans hw4) (hf5.trans hf4) hz5 hrFr5
  obtain ⟨x7, eclr, has7, hp7, hz7⟩ := execPeak_clearRange (σ := σ) (w := w)
    (r_ds + 1) (subAuxCount qTab mScr - 1) (subAuxTail_eq r_ds qTab mScr).le x6
  have hx7 : x7.regs = Function.update (fun _ => 0) (subLcReg r_ds qTab mScr)
      (tableLen rm B Lc Lf) := funext fun reg => by
    rcases lt_trichotomy reg.val r_ds with hlt | heq | hgt
    · rw [hp7 _ (Or.inl (Nat.lt_succ_of_lt hlt)), hp6 _ (Nat.lt_succ_of_lt hlt),
        show reg = Fin.castAdd _ ⟨reg.val, hlt⟩ from rfl, hleft5,
        Function.update_of_ne (Fin.ne_of_val_ne hlt.ne)]
    · rw [show reg = subLcReg r_ds qTab mScr from Fin.ext heq, hp7 _ (Or.inl (Nat.lt_succ_self _)),
        hp6 _ (Nat.lt_succ_self _), hlen5, Function.update_self]
    · rw [hz7 _ hgt ((subAuxTail_eq r_ds qTab mScr).symm ▸ reg.isLt),
        Function.update_of_ne (Fin.ne_of_val_ne hgt.ne')]
  have es := CodeExecPeak.of_execBounded_zero (σ := σ) (x := x1)
    (ExecBounded.of_execWithin_regOnly (bankSpanCode_isRegOnly B _ _ _ _ _) hys)
  refine ⟨⟨tabWidth, tableLen rm B Lc Lf, (x5.addressSpaces tTab).mem⟩, rfl, rfl, hw4 ▸ htab,
    (CodeExecPeak.seq_eq_same (CodeExecPeak.const hfit_hdr) (fun _ => le_rfl) <|
      CodeExecPeak.seq_eq_same es (fun _ => le_rfl) <| CodeExecPeak.seq_eq_le eg <|
      CodeExecPeak.seq_eq_same eb (fun p => (frontier_eq_of_port (by simp [has3, hf4]) hne4 p).ge)
        <| CodeExecPeak.seq_eq_same eh (fun p => (frontier_eq_of_port hf5 hne5 p).ge) <|
      CodeExecPeak.seq_eq esh <|
        eclr.mono (fun _ _ ⟨hz, hp⟩ => ⟨hz.trans (Data.ext hx7 (has7.trans has6)), fun p => by
          rcases eq_or_ne p tTab with rfl | hpt
          · cases rm <;> simp [hp, hf5, hf4, has6, prependBank, tableLen, BankSpec.extraWords]
          · simp [hp, hpt, hne5' p hpt, has6]⟩) le_rfl).mono_bound ?_⟩
  cases rm <;> dsimp only [buildTableTime, subAuxCount] <;> omega

/-! ## Non-vacuity examples -/

section Examples

private def exBank : BankSpec 1 where
  cMax := 2
  hc2 := le_rfl
  rSplit := 1
  w₀ := 2
  hr1 := le_rfl
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := Fin.forall_fin_one.mpr (by decide)
  subOps := fun _ _ _ => 1
  nRegs := fun _ => 1
  prog := fun _ => [.op (.const 0 1), .halt 0]
  hnw := fun _ ⟨_, hw, hr⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact hr
  hrun := fun _ k _ => by
    have hf : Fits (2 * (k + 1)) 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
    refine ⟨2, ?_, WordRAM.Executes.of_run (fuel := 2) ?_⟩
    · exact Nat.pow_le_pow_right two_pos (show 1 ≤ 2 * (k + 1) by omega)
    · simp [WordRAM.run, WordRAM.step, WordRAM.State.init, WordRAM.Op.eval, WordRAM.Data.put, hf,
        WordRAM.Data.set]

private def exFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 0
  compat := ![fun _ _ => 1]
  friendly := Fin.elim0
  compat_ok := Fin.forall_fin_one.mpr ⟨2, le_rfl, 1, exBank.prog 0, exBank.hnw 0, exBank.hrun 0⟩
  friendly_ok := fun j => j.elim0

private def exLower : MixedSubLower exFamily 1 LookupEmitter.wordAligned.nScr
    LookupEmitter.wordAligned.cost 0 2 where
  B := exBank
  emitOp env _ rk rx dst scr :=
    LookupEmitter.wordAligned.emit (fun j => env (Fin.castAdd 1 ⟨j.val, by omega⟩))
      (env (Fin.natAdd 4 0)) rk rx dst scr
  hnw _ _ _ _ _ _ := LookupEmitter.wordAligned.not_readsWidth _ _ _ _ _ _
  hstoreFree _ _ _ _ _ _ := LookupEmitter.wordAligned_storeFree _ _ _ _ _ _
  hstep bank env i rk rx dst scr d v hops hcaps hok hrep _ hscr hdis hbd henv hv := by
    fin_cases i
    dsimp only [exFamily, MixedOpFamily.toBasis, extendBitOps] at hv
    split_ifs at hv with hc
    obtain ⟨hcap_ok, hlt⟩ := hc
    have hv1 : 1 = v := Option.some.inj hv
    subst hv1
    have hk : d.regs rk ≤ bank.caps 0 := by
      rw [hcaps]
      exact of_decide_eq_true hcap_ok
    obtain ⟨hw, hlok, hnum, hcw⟩ := hok.2 0
    have hlay : d.regs ∘ (fun j : Fin 4 => env (Fin.castAdd 1 ⟨j.val, by omega⟩)) =
        tableLayoutWords (bank.layouts 0) := funext fun j =>
      (congrFun henv _).trans (by simpa using bank.env_layout 0 j)
    have hfr : d.regs (env (Fin.natAdd 4 0)) = bank.tableEnd :=
      (congrFun henv _).trans bank.env_end
    obtain ⟨y, hy, hm, hdst, hpres⟩ := LookupEmitter.wordAligned.execBounded _ _ rk rx dst scr
      (bank.layouts 0) (bank.caps 0) (d.regs rk) ⟨d.regs rx, hlt⟩ d hscr
      (fun j => match hdis j with | ⟨h1, h2, h3, h4⟩ => ⟨h4 _, h1, h2, h3, fun _ => h4 _⟩)
      hbd hlay hw (hfr ▸ hlok) hnum hcw hk rfl rfl
    refine ⟨y, hfr ▸ hy, hm, hdst.trans ((hrep 0 (d.regs rk) ⟨d.regs rx, hlt⟩ hk).trans ?_), hpres⟩
    simp [hops, exBank]

private def exInitSig : AddressSpaceSig (Option Unit)
  | none => .readWrite .full
  | some () => .readOnly

private def exUnitSig (rm : ResizeMode) : AddressSpaceSig Unit := fun () => .readWrite rm

-- `.full` init with `initFr = 2` on `Option Unit`, then read-only lowering and `haltsPeak_cont`.
private example :
    let mScr := max exBank.buildScr LookupEmitter.wordAligned.nScr
    let len := tableLen .full exBank 1 0
    let inp := WordRAM.AddressSpace.ofList 8 [9]
    let st₀ : AddressSpaceStore (Option Unit) := fun
      | none => ⟨8, 2, fun _ => 0⟩
      | some () => appendWords inp [1, 0, 8]
    let initProg : Code exInitSig .standard (2 + subAuxCount 1 mScr) :=
      .seq (loadInitParamsCode (some ()) 2 1 mScr true)
        (buildTableCode .full none rfl 2 exBank mScr (le_max_left _ _))
    let c : Code (exUnitSig .full) (exFamily.toBasis .standard none none) 2 :=
      .seq (.op (.const 0 1))
        (.seq (.op (.alu (.inr (Fin.castAdd 0 (0 : Fin 1))) 1 ![0, 1]))
          (.op (.store () rfl 0 1)))
    let c' := compileMixedCode (le_max_right exBank.buildScr _) exLower.emitOp c
    let s : AddressSpaceStore Unit := fun () => ⟨8, 2, fun _ => 0⟩
    ¬initProg.ReadsWidth ∧ ¬c'.ReadsWidth ∧
      ∃ tab : WordRAM.AddressSpace,
        tab.width = 8 ∧ tab.frontier = len ∧
        CodeExecPeak 8 initProg (Data.init st₀)
          (fun z pk =>
            z = (Data.init (Function.update st₀ none
              (prependBank (fun j : Fin len => tab.mem j.val) ⟨8, 2, fun _ => 0⟩))).set
              (subLcReg 2 1 mScr) len ∧
            ∀ p, pk p = if p = none then 2 + (hdrW 1 + exBank.extraWords 1 0)
              else (st₀ p).frontier)
          (8 + buildTableTime .full exBank mScr 1 0) ∧
        HaltsPeak 8 c'.program (.init (tableBankStore tab s))
          (fun fin pk => fin none = tab ∧ (fin (some ())).mem 1 = 1 ∧
            pk none ≤ len ∧ pk (some ()) ≤ 2)
          (tableStepFactor 1 LookupEmitter.wordAligned.nScr LookupEmitter.wordAligned.cost * 3 +
            0 + 1) := by
  intro mScr len inp st₀ initProg c c' s
  obtain ⟨y, hy, has, hregs, hLc, hLf, hW, hleft⟩ :=
    loadInitParamsCode_execPeak (σ := exInitSig) (tIn := some ()) (r_ds := 2) (qTab := 1)
      (mScr := mScr) (loadLc := true) (st := st₀) (inp := inp) rfl (by decide)
      (fun _ => by decide) (by decide)
  obtain ⟨tab, htw, htf, htab, hb⟩ := buildTableCode_execPeak (σ := exInitSig) (rm := .full)
    (tTab := none) rfl (tabWidth := 8) (initFr := 2) exBank (le_max_left _ _) (by decide) le_rfl
    (Fin.forall_fin_one.mpr (by decide)) (by decide) hregs (by simp [has, st₀]) hleft hLc hLf hW
  let u1 := (Data.init (r := 2) s).set 0 1
  let u2 := u1.set 1 1
  have hc : CodeExecPeak (σ := exUnitSig .full) 8 (capMixedCode 1 0 c) (Data.init s)
      (fun z pk => z = u2.write () 1 1 ∧ ∀ p, pk p = (s p).frontier) 3 :=
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.const (x := Data.init s) (d := 0) (by decide)) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same
      (CodeExecPeak.op (y := u2) (by
        simp [Op.eval, exFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases, u1, u2,
          Data.set, Data.init, Data.put, Fits]) ⟨rfl, fun _ => max_self _⟩) (fun _ => le_rfl) <|
    CodeExecPeak.store (x := u2) (t := ()) (ht := rfl) (a := 0) (s := 1) (by decide) (by decide)
  have hcap := compileMixedCode_cap_eq (Lc := 1) (Lf := 0)
    (le_max_right exBank.buildScr _) exLower.emitOp c
  have hp₂ : Contains c'.program 0
      ((compileMixedCode (le_max_right exBank.buildScr _) exLower.emitOp
        (capMixedCode 1 0 c)).assemble 0) := by
    rw [hcap]
    exact ⟨[], [.halt], rfl, rfl⟩
  let S := compileMixedCodeSubprogSim exLower (le_max_right exBank.buildScr _)
    rfl rfl (by decide) htab hp₂
  refine ⟨by
      simp only [initProg, Code.readsWidth_seq, not_or]
      exact ⟨loadInitParamsCode_not_readsWidth _ _ _ _ _,
        buildTableCode_not_readsWidth _ _ _ _ _ _ _⟩,
    compileMixedCode_not_readsWidth _ exLower.hnw (by
      simp [c, Op.ReadsWidth, MixedOpFamily.toBasis, extendBitOps]),
    tab, htw, htf,
    CodeExecPeak.seq_eq_same hy (fun p => by simp [has, Data.init]) (has ▸ hb),
    S.haltsPeak_cont (T_cont := 1)
      (compileMixedCodeSubprogSim_rel_entry exLower (le_max_right exBank.buildScr _)
        rfl rfl (by decide) htab (TableBankRel.init 8 tab s))
      hc.program_halts (fun _ _ _ => trivial) ?_⟩
  rintro y₁ y₂ pk₁ pk_sub ⟨_, hfin, rfl, hpk⟩ hex _ _ hsub
  refine .halt (by simp [c', hcap, Code.program]) ⟨hex.tab_eq, ?_, ?_, ?_⟩
  · simp [hex.port_eq (), ← hfin, u2, u1, Data.write, Data.set, Data.setAddressSpace]
  · exact max_le ((hsub none).trans_eq htf) (by simp [hex.tab_eq, htf, len])
  · exact max_le ((hsub (some ())).trans_eq (hpk ())) (by
      simp [hex.port_eq (), ← hfin, u2, u1, s, Data.write, Data.set, Data.setAddressSpace,
        Data.init])

-- `.fixed` init on `Unit` with `tabWidth = 10 > w = 8`, plus `IsSingleRand` on a `rand` program.
private example :
    let mScr := max exBank.buildScr LookupEmitter.wordAligned.nScr
    let len := tableLen .fixed exBank 0 0
    let st₀ : AddressSpaceStore Unit := fun () => ⟨10, len + 1, fun _ => 0⟩
    let x₀ : Data Unit (2 + subAuxCount 1 mScr) := (Data.init st₀).set (subWReg 2 1 mScr) 8
    let c : Code (exUnitSig .fixed) (exFamily.toBasis .standard none none) 2 :=
      .seq (.op (.alu (.inr (Fin.castAdd 0 (0 : Fin 1))) 0 ![0, 1])) (.rand 1 0)
    let c' := compileMixedCode (le_max_right exBank.buildScr _) exLower.emitOp c
    let s : AddressSpaceStore Unit := fun () => ⟨10, 1, fun _ => 0⟩
    ∃ tab : WordRAM.AddressSpace,
      tab.width = 10 ∧ tab.frontier = len ∧
      TableBankRep 8 (exBank.bank (hdrW 1) 8 0 0) tab ∧
      CodeExecPeak 8
        (buildTableCode (σ := exUnitSig .fixed) .fixed () rfl 2 exBank mScr (le_max_left _ _)) x₀
        (fun z pk =>
          z = (Data.init (Function.update st₀ ()
            (prependBank (fun j : Fin len => tab.mem j.val) ⟨10, 1, fun _ => 0⟩))).set
            (subLcReg 2 1 mScr) len ∧
          ∀ p, pk p = if p = () then 1 + (hdrW 1 + exBank.extraWords 0 0) else (st₀ p).frontier)
        (buildTableTime .fixed exBank mScr 0 0) ∧
      ∃ (exitPc : ℕ) (S : SubprogSim 8 8 (capMixedCode 0 0 c).program c'.program exitPc),
        S.q = 0 ∧ S.cExit = 0 ∧ S.IsSingleRand ∧
          S.Rel (.init s) (.init (tableBankStore tab s)) ∧ S.ExitRel = TableBankRel 8 tab ∧
          c'.program[exitPc]? = some .halt := by
  intro mScr len st₀ x₀ c c' s
  obtain ⟨tab, htw, htf, htab, hb⟩ := buildTableCode_execPeak (σ := exUnitSig .fixed) (rm := .fixed)
    (tTab := ()) rfl (w := 8) (tabWidth := 10) (initFr := 1) (Lc := 0) (Lf := 0)
    exBank (le_max_left _ _) (x₀ := x₀) (by decide) (by decide)
    (Fin.forall_fin_one.mpr (by decide)) (by decide)
    (fun i => by
      by_cases hi : i = subWReg 2 1 mScr <;> simp [x₀, Data.set, Data.init, hi, Fits])
    rfl (fun i => Function.update_of_ne (Fin.ne_of_val_ne (Nat.lt_add_right 3 i.isLt).ne) _ _)
    (by simp [x₀, Data.set, Data.init, subLcReg, subWReg])
    (by simp [x₀, Data.set, Data.init, subLfReg, subWReg])
    (by simp [x₀, Data.set, mScr])
  have hcap := compileMixedCode_cap_eq (Lc := 0) (Lf := 0)
    (le_max_right exBank.buildScr _) exLower.emitOp c
  have hp₂ : Contains c'.program 0
      ((compileMixedCode (le_max_right exBank.buildScr _) exLower.emitOp
        (capMixedCode 0 0 c)).assemble 0) := by
    rw [hcap]
    exact ⟨[], [.halt], rfl, rfl⟩
  exact ⟨tab, htw, htf, htab, hb, _,
    compileMixedCodeSubprogSim exLower (le_max_right exBank.buildScr _) rfl rfl (by decide)
      htab hp₂,
    rfl, rfl,
    compileMixedCodeSubprogSim_isSingleRand exLower (le_max_right exBank.buildScr _) rfl rfl
      (by decide) htab hp₂,
    compileMixedCodeSubprogSim_rel_entry exLower (le_max_right exBank.buildScr _) rfl rfl
      (by decide) htab (TableBankRel.init 8 tab s),
    rfl, by simp [c', hcap, Code.program]⟩

-- Boundary: `compileMixedCodeSubprogSim` on a read-only table bank with `tab.width = 4 < w = 8`.
private example :
    let tab := WordRAM.AddressSpace.ofList 4 [5, 2, 2, 8, 7, 0, 1]
    let s : AddressSpaceStore Unit := fun () => ⟨4, 1, fun _ => 0⟩
    let c : Code (exUnitSig .fixed) (exFamily.toBasis .standard (some 0) (some 0)) 2 :=
      .seq (.op (.alu (.inr (Fin.castAdd 0 (0 : Fin 1))) 1 ![0, 0])) (.op (.store () rfl 0 1))
    let c' := compileMixedCode (le_refl LookupEmitter.wordAligned.nScr) exLower.emitOp c
    tab.width < 8 ∧
      HaltsPeak 8 c'.program (.init (tableBankStore tab s))
        (fun fin _ => fin none = tab ∧ (fin (some ())).mem 0 = 1)
        (tableStepFactor 1 LookupEmitter.wordAligned.nScr LookupEmitter.wordAligned.cost * 2 +
          0 + 1) := by
  intro tab s c c'
  have htab : TableBankRep 8 (exBank.bank (hdrW 1) 8 0 0) tab := by
    refine ⟨by simp [tab, Fits], by decide, by decide, by decide,
      exBank.bank_ok (hdrW 1) 8 0 0 (by decide) (Fin.forall_fin_one.mpr (by decide)),
      fun u => by
        fin_cases u <;> decide,
      fun i k x hk => by
        fin_cases i
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0
        simp [StorageBackend.wordAligned_read, BankSpec.bank, BankSpec.tableOffset, exBank, hdrW,
          prefixIndex, tab, WordRAM.AddressSpace.ofList],
      fun a ha => by
        have h4 : Fits 4 (tab.mem a) := (by simp [tab, Fits] : tab.Bounded).1 a ha
        exact h4.mono (by decide)⟩
  let u1 := (Data.init (r := 2) s).set 1 1
  have hc : CodeExecPeak (σ := exUnitSig .fixed) 8 c (Data.init s)
      (fun z pk => z = u1.write () 0 1 ∧ ∀ p, pk p = (s p).frontier) 2 := by
    refine CodeExecPeak.seq_eq_same
      (CodeExecPeak.op (x := Data.init s) (y := u1) ?_ ⟨rfl, fun _ => max_self _⟩)
      (fun _ => le_rfl)
      (CodeExecPeak.store (σ := exUnitSig .fixed) (x := u1) (t := ()) (ht := rfl) (a := 0) (s := 1)
        (by decide) (by decide))
    simp [Op.eval, exFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases, u1,
      Data.set, Data.init, Data.put, Fits]
  have hp₂ : Contains c'.program 0 (c'.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  let S := compileMixedCodeSubprogSim exLower (le_refl _) rfl rfl (by decide) htab hp₂
  refine ⟨by decide, S.haltsPeak_cont (T_cont := 1)
    (compileMixedCodeSubprogSim_rel_entry exLower (le_refl _) rfl rfl (by decide) htab
      (TableBankRel.init 8 tab s))
    hc.program_halts (fun _ _ _ => trivial) ?_⟩
  rintro _ _ _ _ ⟨_, hfin, rfl, _⟩ hex _ _ _
  refine .halt (by simp [c', Code.program]) ⟨hex.tab_eq, ?_⟩
  simp [hex.port_eq (), ← hfin, u1, Data.write, Data.set, Data.setAddressSpace]

end Examples

end Cslib.DataStructure.WordRAM.FourRussians.AddressSpace

end

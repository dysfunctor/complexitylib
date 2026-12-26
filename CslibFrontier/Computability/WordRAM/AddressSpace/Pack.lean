/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Call
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Foundations.Data.Fin.Fold
import CslibFrontier.Tactic.Fits

/-!
# Single-pass `k`-ary runtime-length address space packing

Packs `k` non-resizable prefix address spaces and one suffix address space (read-only, fixed, or
resizable) into one backing port `tHost : ι` in a single `adapterMacro` pass over
`AddressSpaceAdapter.fixedSlice`, `AddressSpaceAdapter.tailSlice`, and
`AddressSpaceAdapter.passthrough` (`CslibFrontier.Computability.WordRAM.AddressSpace.Call`).
Cells `[0, k)` store runtime lengths `L : Fin k → ℕ`, `[packOffset L i, packOffset L i + L i)`
hosts `Sum.inl i` (`sf i ≤ .readWrite .fixed`), `[packOffset L k, frontier)` hosts
`Sum.inr tHost` (`σ tHost`), and `packAdapters` delegates `Sum.inr i` (`i ≠ tHost`) to a caller
adapter (`packWithHeader` uses `passthrough`). Packed banks share `tHost`'s cell width, and
storing `L i` requires `Fits width (L i)`. Because `[0, k)` is unowned, `CallFrame` preserves the
header. All `k + 1` host slices share `rTmp`, so `PackRegs k r_c r_p` uses `r_c + 2 * k + 2`
registers and dilation stays constant at `c = 3` (independent of `k`).

`packPrologue` takes `3 * k` instructions (empty at `k = 0`, valid at `w = 0`; `3` at `k = 1`) and
is proved from `Data.init st₂` inside `packWithHeaderWrappedSim` to load `rBase i`, `rLen i`, and
`rTail` while preserving callee zeros. `packWithHeaderWrappedSim` yields `cPre = 3 * k`, `c = 3`,
`q = 0`, `cHalt = 1`, and `StepSimCore.IsSingleRand`. For `k = 1`, `packInitPrefix` runs a
`Unit`-port builder on `[1, frontier)` in `ResizeMode.full` or `ResizeMode.fixed` in at most
`3 * T_pre + (if rm = .full then 6 else 5)` steps. Port-indexed declarations are
universe-polymorphic in `ι : Type*`. Original library infrastructure; no cited theorem.

## Main definitions

* `packOffset`, `HasPackHeader`, `packBank`, `packBank_frontier`, `dropBank_packBank`: cumulative
  offset, header predicate, and `prependBank`-based packing (with `@[simp]` frontier/drop lemmas).
* `PackRegs`, `PackRegs.regMap`, `PackRegs.rBase`, `PackRegs.rLen`, `PackRegs.rTail`,
  `PackRegs.rTmp`, `PackRegs.regMap_inj`, `PackRegs.Loaded`: injective `r_c + 2 * k + 2` register
  layout, slot projections, and loaded-offset predicate.
* `packAdapters`, `packBody`: single-pass adapter family over `Sum.elim sf σ` and prologue-less
  `adapterMacro` lowering.
* `packPrologue`, `packPrologue_size`, `packWithHeader`: `3 * k`-step prologue (`@[simp]` size) and
  wrapped structured call.
* `PackExitRel`, `packWithHeaderWrappedSim`: exit-store relation and computable `WrappedSim`.
* `packInitPrefix`: single-prefix (`k = 1`) initialization code.

## Main results

* `hasPackHeader_packBank`, `Bounded.packBank`, `slice_packBank_prefix`, `slice_packBank_tail`:
  header, boundedness, and slice-extraction laws.
* `packAdapters_valid`, `packBody_not_readsWidth`, `packAdapters_maxSteps`,
  `packAdapters_headroom`, `packAdapters_host_frontier_le`, `packAdapters_host_exit`,
  `packAdapters_entry`: validity, `¬ReadsWidth`, `maxSteps ≤ 3`, headroom, frontier/exit, entry.
* `packWithHeader_not_readsWidth`, `packWithHeader_isSingleRand`, `PackExitRel.dropBank_eq`,
  `PackExitRel.host_eq_packBank`: `¬ReadsWidth`, single-`rand`, and bounded-store exit identities.
* `packInitPrefix_not_readsWidth`, `packInitPrefix_detReach`: `¬ReadsWidth` and
  zero-suffix-preserving `DetReach` specification for `packInitPrefix`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

open Cslib.ForMathlib.Fin (foldl_invariant)
open Cslib.Program (Contains)
open Cslib.WordRAM.RegisterReduce (exactAdditive not_readsWidth_exactAdditive)
open AddressSpaceAdapter (fixedSlice passthrough tailSlice)
open Function (update update_self update_of_ne)

/-! ## Storage layout -/

/-- Starting offset of prefix bank `j` (`j < k`) and of the suffix bank (`j = k`) after a `k`-word
header at `[0, k)`. Indices `j > k` clamp to `packOffset L k`. -/
@[expose] def packOffset {k : ℕ} (L : Fin k → ℕ) : ℕ → ℕ
  | 0 => k
  | j + 1 => packOffset L j + if h : j < k then L ⟨j, h⟩ else 0

/-- `b` stores the `k`-word length header `L` at `[0, k)` and has frontier `≥ packOffset L k`. -/
@[expose] def HasPackHeader {k : ℕ} (L : Fin k → ℕ) (b : AddressSpace) : Prop :=
  packOffset L k ≤ b.frontier ∧ ∀ i : Fin k, b.mem i.val = L i

/-- Pack `k` prefix banks `pre` and `tail` (width `tail.width`): cell `i < k` stores
`(pre i).frontier`, `[packOffset L i, packOffset L i + (pre i).frontier)` stores live cells of
`pre i` (ignoring `(pre i).width` and cells at/above frontier), followed by `tail`. -/
@[expose] def packBank {k : ℕ} (pre : Fin k → AddressSpace) (tail : AddressSpace) : AddressSpace :=
  let L : Fin k → ℕ := fun i => (pre i).frontier
  prependBank (fun a : Fin (packOffset L k) =>
    if h : a.val < k then L ⟨a.val, h⟩
    else Fin.foldl k (fun acc i =>
      if packOffset L i.val ≤ a.val ∧ a.val < packOffset L i.val + L i then
        (pre i).mem (a.val - packOffset L i.val) else acc) 0) tail

private abbrev packPre {k : ℕ} (pre : Fin k → AddressSpace) (a : ℕ) : ℕ :=
  let L : Fin k → ℕ := fun i => (pre i).frontier
  if h : a < k then L ⟨a, h⟩
  else Fin.foldl k (fun acc i =>
    if packOffset L i.val ≤ a ∧ a < packOffset L i.val + L i then
      (pre i).mem (a - packOffset L i.val) else acc) 0

private theorem packOffset_succ_fin {k : ℕ} (L : Fin k → ℕ) (i : Fin k) :
    packOffset L (i.val + 1) = packOffset L i.val + L i := by
  simp only [packOffset, i.isLt, ↓reduceDIte]

private theorem packOffset_mono {k : ℕ} (L : Fin k → ℕ) {i j : ℕ} (h : i ≤ j) :
    packOffset L i ≤ packOffset L j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

private theorem packOffset_add_le {k : ℕ} (L : Fin k → ℕ) (i : Fin k) {m : ℕ} (hm : i.val < m) :
    packOffset L i.val + L i ≤ packOffset L m :=
  (packOffset_succ_fin L i).symm.trans_le (packOffset_mono L hm)

private theorem packOffset_cases {k : ℕ} (L : Fin k → ℕ) {a : ℕ} : ∀ {m}, m ≤ k →
    a < packOffset L m → a < k ∨ ∃ i : Fin k, packOffset L i.val ≤ a ∧ a < packOffset L i.val + L i
  | 0, _, h => Or.inl h
  | m + 1, hm, h =>
    if hlt : a < packOffset L m then packOffset_cases L (Nat.le_of_succ_le hm) hlt
    else Or.inr ⟨⟨m, hm⟩, Nat.le_of_not_lt hlt, (packOffset_succ_fin L ⟨m, hm⟩) ▸ h⟩

private theorem packPre_eq {k : ℕ} (pre : Fin k → AddressSpace) {a : ℕ} (i : Fin k)
    (hlo : packOffset (fun j => (pre j).frontier) i.val ≤ a)
    (hhi : a < packOffset (fun j => (pre j).frontier) i.val + (pre i).frontier) :
    packPre pre a = (pre i).mem (a - packOffset (fun j => (pre j).frontier) i.val) := by
  let L : Fin k → ℕ := fun j => (pre j).frontier
  refine (dite_eq_right (Nat.not_lt_of_ge ((packOffset_mono L (Nat.zero_le _)).trans hlo))).trans ?_
  refine foldl_invariant (fun m v => i.val < m → v = (pre i).mem (a - packOffset L i.val)) _ 0
    (fun h => absurd h (Nat.not_lt_zero _)) (fun j _ ih hm => ?_) i.isLt
  rcases eq_or_ne j.val i.val with he | hne
  · obtain rfl : j = i := Fin.ext he
    exact ite_eq_left ⟨hlo, hhi⟩
  · have hle := packOffset_add_le L i (show i.val < j.val by omega)
    exact (ite_eq_right fun h => Nat.not_le_of_lt (hhi.trans_le hle) h.1).trans (ih (by omega))

/-- `packBank` allocates `packOffset (fun i => (pre i).frontier) k + tail.frontier` cells. -/
@[simp] theorem packBank_frontier {k : ℕ} (pre : Fin k → AddressSpace) (tail : AddressSpace) :
    (packBank pre tail).frontier = packOffset (fun i => (pre i).frontier) k + tail.frontier :=
  Nat.add_comm _ _

/-- `packBank pre tail` carries the header of prefix-bank frontiers at `[0, k)`. -/
theorem hasPackHeader_packBank {k : ℕ} (pre : Fin k → AddressSpace) (tail : AddressSpace) :
    HasPackHeader (fun i => (pre i).frontier) (packBank pre tail) :=
  ⟨Nat.le_add_left _ _, fun i =>
    (prependMem_lt (r := packOffset (fun j => (pre j).frontier) k) (fun a => packPre pre a.val)
      tail.mem ⟨i.val, i.isLt.trans_le (packOffset_mono _ (Nat.zero_le k))⟩).trans
      (dite_eq_left i.isLt)⟩

/-- `packBank pre tail` is bounded when `tail` is and prefix live cells/frontiers fit its width. -/
theorem Bounded.packBank {k : ℕ} {pre : Fin k → AddressSpace} {tail : AddressSpace}
    (htail : tail.Bounded)
    (hpre : ∀ (i : Fin k) (a : ℕ), a < (pre i).frontier → Fits tail.width ((pre i).mem a))
    (hfit : ∀ i : Fin k, Fits tail.width (pre i).frontier) : (packBank pre tail).Bounded := by
  refine htail.prependBank fun ⟨a, ha⟩ => ?_
  change Fits tail.width (packPre pre a)
  rcases packOffset_cases (fun i => (pre i).frontier) le_rfl ha with hk | ⟨i, hlo, hhi⟩
  · simpa only [packPre, hk, ↓reduceDIte] using hfit ⟨a, hk⟩
  · exact (packPre_eq pre i hlo hhi).symm ▸ hpre i _ (by omega)

/-- Slicing prefix bank `i`'s interval from `packBank pre tail` recovers `pre i` when it shares
`tail.width` and is zero at and above its frontier. -/
theorem slice_packBank_prefix {k : ℕ} (pre : Fin k → AddressSpace) {tail : AddressSpace}
    (i : Fin k) (hw : (pre i).width = tail.width)
    (hzero : ∀ a, (pre i).frontier ≤ a → (pre i).mem a = 0) :
    (packBank pre tail).slice (packOffset (fun j => (pre j).frontier) i.val) (pre i).frontier =
      pre i :=
  (slice_prependBank_of_le _ _ (packOffset_add_le _ i i.isLt)).trans <|
    AddressSpace.ext hw.symm rfl (funext fun u => by
      by_cases hu : u < (pre i).frontier
      · exact (dite_eq_left hu).trans ((packPre_eq pre i (Nat.le_add_right _ _)
          (Nat.add_lt_add_left hu _)).trans (congrArg (pre i).mem (Nat.add_sub_cancel_left _ _)))
      · exact (dite_eq_right hu).trans (hzero u (Nat.le_of_not_lt hu)).symm)

/-- Dropping the header and all `k` prefix banks from `packBank pre tail` recovers `tail`. -/
@[simp] theorem dropBank_packBank {k : ℕ} (pre : Fin k → AddressSpace) (tail : AddressSpace) :
    dropBank (packOffset (fun i => (pre i).frontier) k) (packBank pre tail) = tail :=
  dropBank_prependBank _ tail

/-- Slicing the suffix of `packBank pre tail` recovers `tail` when zero at and above frontier. -/
theorem slice_packBank_tail {k : ℕ} (pre : Fin k → AddressSpace) {tail : AddressSpace}
    (hzero : ∀ a, tail.frontier ≤ a → tail.mem a = 0) :
    (packBank pre tail).slice (packOffset (fun i => (pre i).frontier) k) tail.frontier = tail :=
  slice_prependBank_right _ hzero

private theorem packBank_slice_dropBank {k : ℕ} {L : Fin k → ℕ} {b : AddressSpace}
    (h : HasPackHeader L b) :
    packBank (fun i => b.slice (packOffset L i.val) (L i)) (dropBank (packOffset L k) b) = b := by
  let pre : Fin k → AddressSpace := fun i => b.slice (packOffset L i.val) (L i)
  have hL : (fun i => (pre i).frontier) = L := funext fun i =>
    Nat.min_eq_left (Nat.le_sub_of_add_le
      ((Nat.add_comm _ _).trans_le ((packOffset_add_le L i i.isLt).trans h.1)))
  have hpre : ∀ a < packOffset L k, packPre pre a = b.mem a := fun a ha => by
    rcases packOffset_cases L le_rfl ha with hk | ⟨i, hlo, hhi⟩
    · exact (dite_eq_left hk).trans ((congrFun hL ⟨a, hk⟩).trans (h.2 ⟨a, hk⟩).symm)
    · have hsub := Nat.add_sub_cancel' hlo
      rw [packPre_eq pre i (hL.symm ▸ hlo) (by rwa [hL, congrFun hL i]), hL]
      exact (ite_eq_left ⟨by omega, hsub.symm ▸ ha.trans_le h.1⟩).trans (congrArg b.mem hsub)
  change packBank pre (dropBank (packOffset L k) b) = b
  rw [← hL]
  exact (congrArg (prependBank · _) (funext fun ⟨a, ha⟩ => hpre a (hL ▸ ha))).trans
    (prependBank_dropBank (hL.symm ▸ h.1))

/-! ## Register layout -/

/-- Register layout embedding `r_c` callee, `k` base, `k` length, one `rTail`, and one shared `rTmp`
register into `r_p` caller registers, permitting `r_p > r_c + 2 * k + 2`. -/
structure PackRegs (k r_c r_p : ℕ) where
  /-- Assignment of the `r_c + 2 * k + 2` packed register slots into `Fin r_p`. -/
  slot : Fin (r_c + 2 * k + 2) → Fin r_p
  /-- All assigned register slots are pairwise distinct. -/
  slot_inj : Function.Injective slot

namespace PackRegs

variable {k r_c r_p : ℕ} (regs : PackRegs k r_c r_p)

/-- Embedding of callee registers into caller registers. -/
abbrev regMap (c : Fin r_c) : Fin r_p := regs.slot ⟨c.val, by omega⟩

/-- Parameter register holding the base offset of prefix bank `i`. -/
abbrev rBase (i : Fin k) : Fin r_p := regs.slot ⟨r_c + i.val, by omega⟩

/-- Parameter register holding the runtime length of prefix bank `i`. -/
abbrev rLen (i : Fin k) : Fin r_p := regs.slot ⟨r_c + k + i.val, by omega⟩

/-- Parameter register holding the suffix base offset `packOffset L k`. -/
abbrev rTail : Fin r_p := regs.slot ⟨r_c + 2 * k, by omega⟩

/-- Scratch register shared by all `k + 1` host-slice adapters (and optional non-host adapters). -/
abbrev rTmp : Fin r_p := regs.slot ⟨r_c + (2 * k + 1), by omega⟩

private abbrev rBound (j : ℕ) : Fin r_p :=
  regs.slot ⟨if j < k then r_c + j else r_c + 2 * k, by split_ifs <;> omega⟩

private theorem slot_ne {a b : ℕ} {ha : a < r_c + 2 * k + 2} {hb : b < r_c + 2 * k + 2}
    (h : a ≠ b) : regs.slot ⟨a, ha⟩ ≠ regs.slot ⟨b, hb⟩ :=
  fun he => h (congrArg Fin.val (regs.slot_inj he))

/-- Distinct callee registers occupy distinct caller registers. -/
theorem regMap_inj : Function.Injective regs.regMap :=
  fun _ _ h => Fin.ext (Fin.mk.inj (regs.slot_inj h))

/-- Register file `rv` holds the header-at-`0` base, length, and tail offsets for `L`. -/
structure Loaded (L : Fin k → ℕ) (rv : Fin r_p → ℕ) : Prop where
  /-- Each prefix-base register holds `packOffset L i.val`. -/
  base : ∀ i : Fin k, rv (regs.rBase i) = packOffset L i.val
  /-- Each prefix-length register holds `L i`. -/
  len : ∀ i : Fin k, rv (regs.rLen i) = L i
  /-- The suffix-base register holds `packOffset L k`. -/
  tail : rv regs.rTail = packOffset L k

end PackRegs

/-! ## Adapter family and prologue-less lowering -/

private theorem update3_of_ne {α β : Type*} [DecidableEq α] {f : α → β} {a b c r : α}
    {u v w : β} (ha : r ≠ a) (hb : r ≠ b) (hc : r ≠ c) :
    update (update (update f a u) b v) c w r = f r :=
  (update_of_ne hc _ _).trans ((update_of_ne hb _ _).trans (update_of_ne ha _ _))

private structure TailFacts (b rv : ℕ) (host sub : AddressSpace) : Prop where
  reg_eq : rv = b
  le_fr : b ≤ host.frontier
  slice_eq : host.slice b (host.frontier - b) = sub
  fr_le : host.frontier ≤ b + sub.frontier

private theorem tailSlice_rel_facts {ι_c ι_p : Type*} [DecidableEq ι_p]
    {σ_c : AddressSpaceSig ι_c} {σ_p : AddressSpaceSig ι_p} {B : Basis} {r_c r_p b : ℕ}
    {ad : ∀ p, AddressSpaceAdapter σ_p (σ_c p) B r_p} {rm : Fin r_c → Fin r_p}
    {x₀ u₂ : Data ι_p r_p} {u₁ : Data ι_c r_c} {p : ι_c} {t : ι_p} {hcompat : σ_c p ≤ σ_p t}
    {φ : exactAdditive.Simulates B} {rB rTmp : Fin r_p} {hbt : rB ≠ rTmp}
    (had : ad p = tailSlice t (σ_c p) hcompat φ rB rTmp hbt) (hv : AdaptersValid ad rm x₀.regs)
    (hb : x₀.regs rB = b) (hr : AdapterRel ad rm x₀ u₁ u₂) :
    TailFacts b (u₂.regs rB) (u₂.addressSpaces t) (u₁.addressSpaces p) := by
  have hub := (hr.frame.param_regs_eq hv p (had ▸ rfl : rB ∈ (ad p).paramRegs)).trans hb
  have hinv : b ≤ (u₂.addressSpaces t).frontier := by
    simpa only [had, tailSlice, hub] using hr.inv p
  have hsl : (u₂.addressSpaces t).slice b ((u₂.addressSpaces t).frontier - b) =
      u₁.addressSpaces p := by simpa only [had, tailSlice, hub] using hr.views_eq p
  have hvf : (u₂.addressSpaces t).frontier - b = (u₁.addressSpaces p).frontier :=
    (Nat.min_self _).symm.trans (congrArg AddressSpace.frontier hsl)
  exact ⟨hub, hinv, hsl, by omega⟩

private theorem le_hostPeak {ι : Type*} [DecidableEq ι] (tHost : ι) {a : ℕ} {f g : ι → ℕ}
    (ha : f tHost ≤ a) (hf : ∀ t, t ≠ tHost → f t ≤ g t) :
    f ≤ fun t => if t = tHost then a else g t := fun t => by
  by_cases ht : t = tHost
  · simp only [ht, ↓reduceIte, ha]
  · simp only [ht, ↓reduceIte, hf t ht]

private theorem hostPeak_le {ι : Type*} [DecidableEq ι] (tHost : ι) {a₁ a₂ : ℕ} {f₁ f₂ : ι → ℕ}
    (ha : a₁ ≤ a₂) (hf : ∀ t, t ≠ tHost → f₁ t ≤ f₂ t) :
    (fun t => if t = tHost then a₁ else f₁ t) ≤ fun t => if t = tHost then a₂ else f₂ t :=
  le_hostPeak tHost ((ite_eq_left rfl).trans_le ha) (fun t h => (ite_eq_right h).trans_le (hf t h))

private theorem exactAdd_execPeak {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r w v : ℕ} (φ : exactAdditive.Simulates B) {d a b : Fin r} {x : Data ι r}
    (hsum : x.regs a + x.regs b = v) (hfit : Fits w v) :
    CodeExecPeak (σ := σ) w (.op (exactAddOp φ d a b)) x
      (fun y pk => y = x.set d v ∧ ∀ t, pk t = (x.addressSpaces t).frontier) 1 :=
  .op (by rw [eval_exactAddOp (σ := σ) φ (hsum.symm ▸ hfit), hsum]) ⟨rfl, fun _ => max_self _⟩

section PackAdapters

variable {k : ℕ} {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p : ℕ}

/-- Single-pass adapter family on `Sum.elim sf σ`: `fixedSlice` for each `Sum.inl j` and `tailSlice`
for `Sum.inr tHost` on `tHost` (sharing `rTmp`), and `other i hi` for `Sum.inr i` (`i ≠ tHost`). -/
@[expose] def packAdapters (tHost : ι) (sf : AddressSpaceSig (Fin k))
    (hfix : ∀ j, sf j ≤ .readWrite .fixed) (hhost : ∀ j, sf j ≤ σ tHost)
    (φ : exactAdditive.Simulates B) (regs : PackRegs k r_c r_p)
    (other : ∀ i, i ≠ tHost → AddressSpaceAdapter σ (σ i) B r_p) :
    ∀ p : Fin k ⊕ ι, AddressSpaceAdapter σ (Sum.elim sf σ p) B r_p
  | .inl j => fixedSlice tHost (sf j) (hfix j) (hhost j) φ (regs.rBase j) (regs.rLen j) regs.rTmp
      (by exact regs.slot_ne (by omega)) (by exact regs.slot_ne (by omega))
  | .inr i => if h : i = tHost then
      tailSlice tHost (σ i) (congrArg σ h).le φ regs.rTail regs.rTmp
        (by exact regs.slot_ne (by omega))
    else other i h

private theorem packAdapters_cases {tHost : ι} {sf : AddressSpaceSig (Fin k)}
    {hfix : ∀ j, sf j ≤ .readWrite .fixed} {hhost : ∀ j, sf j ≤ σ tHost}
    {φ : exactAdditive.Simulates B} {regs : PackRegs k r_c r_p}
    {other : ∀ i, i ≠ tHost → AddressSpaceAdapter σ (σ i) B r_p}
    (P : ∀ p, AddressSpaceAdapter σ (Sum.elim sf σ p) B r_p → Prop)
    (hf : ∀ j, P (.inl j) (fixedSlice tHost (sf j) (hfix j) (hhost j) φ (regs.rBase j)
      (regs.rLen j) regs.rTmp (regs.slot_ne (by omega)) (regs.slot_ne (by omega))))
    (ht : P (.inr tHost) (tailSlice tHost (σ tHost) le_rfl φ regs.rTail regs.rTmp
      (regs.slot_ne (by omega))))
    (ho : ∀ i (hi : i ≠ tHost), P (.inr i) (other i hi)) (p : Fin k ⊕ ι) :
    P p (packAdapters tHost sf hfix hhost φ regs other p) := by
  rcases p with j | i
  · exact hf j
  · by_cases hi : i = tHost
    · subst hi
      simpa only [packAdapters, ↓reduceDIte] using ht
    · simpa only [packAdapters, hi, ↓reduceDIte] using ho i hi

variable (tHost : ι) (sf : AddressSpaceSig (Fin k)) (hfix : ∀ j, sf j ≤ .readWrite .fixed)
  (hhost : ∀ j, sf j ≤ σ tHost) (φ : exactAdditive.Simulates B) (regs : PackRegs k r_c r_p)
  (other : ∀ i, i ≠ tHost → AddressSpaceAdapter σ (σ i) B r_p)

/-- Prologue-less single-pass lowering of `code` over `Sum.elim sf σ` through `packAdapters`. -/
@[expose] def packBody (code : Code (Sum.elim sf σ) B r_c) : Code σ B r_p :=
  (adapterMacro (packAdapters tHost sf hfix hhost φ regs other) regs.regMap).compileCode code

/-- `packAdapters` is valid for a loaded layout `L` when each `other i hi` targets `i`, uses scratch
at most `regs.rTmp`, and keeps `paramRegs` disjoint from `Set.range regs.regMap` and `regs.rTmp`. -/
theorem packAdapters_valid {L : Fin k → ℕ} {initRegs : Fin r_p → ℕ}
    (hld : regs.Loaded L initRegs) (hoth_tgt : ∀ i hi, (other i hi).target = i)
    (hoth_scr : ∀ i hi {r}, r ∈ (other i hi).scratch → r = regs.rTmp)
    (hoth_par : ∀ i hi {r}, r ∈ (other i hi).paramRegs →
      r ∉ Set.range regs.regMap ∧ r ≠ regs.rTmp) :
    AdaptersValid (packAdapters tHost sf hfix hhost φ regs other) regs.regMap initRegs := by
  let ad := packAdapters tHost sf hfix hhost φ regs other
  have hscr : ∀ p {r}, r ≠ regs.rTmp → r ∉ (ad p).scratch :=
    packAdapters_cases (fun _ a => ∀ {r}, r ≠ regs.rTmp → r ∉ a.scratch)
      (fun _ _ h => h) (fun {_} h => h) (fun i hi _ h hm => h (hoth_scr i hi hm))
  have htgt : ∀ p, (ad p).target = Sum.elim (fun _ => tHost) id p :=
    packAdapters_cases (fun p a => a.target = Sum.elim (fun _ => tHost) id p)
      (fun _ => rfl) rfl hoth_tgt
  have hpar : ∀ p {r}, r ∈ (ad p).paramRegs → r ∉ Set.range regs.regMap ∧ r ≠ regs.rTmp :=
    packAdapters_cases (fun _ a => ∀ {r}, r ∈ a.paramRegs →
        r ∉ Set.range regs.regMap ∧ r ≠ regs.rTmp)
      (fun _ _ hr => by
        rcases hr with rfl | rfl <;>
          exact ⟨fun ⟨_, hc⟩ => regs.slot_ne (by omega) hc, regs.slot_ne (by omega)⟩)
      (fun {_} hr => Set.mem_singleton_iff.mp hr ▸
        ⟨fun ⟨_, hc⟩ => regs.slot_ne (by omega) hc, regs.slot_ne (by omega)⟩)
      hoth_par
  have hns (j : Fin k) (i : ι) (idx : ℕ) (ht : (ad (.inl j)).target = (ad (.inr i)).target) :
      ¬((ad (.inl j)).owns initRegs idx ∧ (ad (.inr i)).owns initRegs idx) := by
    obtain rfl : i = tHost := (htgt (.inr i)).symm.trans ht.symm
    rintro ⟨hp, hq⟩
    simp only [ad, packAdapters, ↓reduceDIte, fixedSlice, tailSlice, hld.base, hld.len,
      hld.tail] at hp hq
    exact Nat.not_le_of_lt (hp.2.trans_le (packOffset_add_le L j j.isLt)) hq
  refine ⟨regs.regMap_inj, fun p _ => hscr p (regs.slot_ne (by omega)),
    fun p c hr => (hpar p hr).1 ⟨c, rfl⟩, fun p q _ hr => hscr q (hpar p hr).2,
    fun p q hpq _ ht idx ⟨hp, hq⟩ => ?_⟩
  rcases p with j₁ | i <;> rcases q with j₂ | j
  · simp only [packAdapters, fixedSlice, hld.base, hld.len] at hp hq
    rcases Nat.lt_or_gt_of_ne (fun h => hpq (congrArg Sum.inl (Fin.ext h))) with hlt | hlt
    · exact Nat.not_le_of_lt (hp.2.trans_le (packOffset_add_le L j₁ hlt)) hq.1
    · exact Nat.not_le_of_lt (hq.2.trans_le (packOffset_add_le L j₂ hlt)) hp.1
  · exact hns j₁ j idx ht ⟨hp, hq⟩
  · exact hns j₂ i idx ht.symm ⟨hq, hp⟩
  · exact hpq (congrArg Sum.inr ((htgt (.inr i)).symm.trans (ht.trans (htgt (.inr j)))))

/-- `packBody` preserves `¬ReadsWidth` when each non-host adapter satisfies `NotReadsWidth`. -/
theorem packBody_not_readsWidth (hoth : ∀ i hi, (other i hi).NotReadsWidth)
    {code : Code (Sum.elim sf σ) B r_c} (hc : ¬code.ReadsWidth) :
    ¬(packBody tHost sf hfix hhost φ regs other code).ReadsWidth :=
  adapterMacro_compileCode_not_readsWidth regs.regMap (packAdapters_cases (fun _ a =>
    a.NotReadsWidth) (fun _ => AddressSpaceAdapter.fixedSlice_notReadsWidth ..)
    (AddressSpaceAdapter.tailSlice_notReadsWidth ..) hoth) hc

/-- Every adapter in `packAdapters` has `maxSteps ≤ 3` when each non-host adapter does. -/
theorem packAdapters_maxSteps (hoth : ∀ i hi, (other i hi).maxSteps ≤ 3) (p : Fin k ⊕ ι) :
    (packAdapters tHost sf hfix hhost φ regs other p).maxSteps ≤ 3 :=
  packAdapters_cases (fun _ a => a.maxSteps ≤ 3) (fun _ => le_rfl) le_rfl hoth p

/-- Headroom for `packAdapters` from `Fits w (packOffset L k + pk (.inr tHost))` and `other`. -/
theorem packAdapters_headroom {w : ℕ} {L : Fin k → ℕ} {initRegs : Fin r_p → ℕ}
    (hld : regs.Loaded L initRegs) {pk : Fin k ⊕ ι → ℕ}
    (hfit : Fits w (packOffset L k + pk (.inr tHost)))
    (hoth : ∀ i hi, (other i hi).headroom w initRegs (pk (.inr i))) (p : Fin k ⊕ ι) :
    (packAdapters tHost sf hfix hhost φ regs other p).headroom w initRegs (pk p) :=
  packAdapters_cases (fun p a => a.headroom w initRegs (pk p))
    (fun j => Or.inr ((congrArg₂ (· + ·) (hld.base j) (hld.len j)).trans_le
      ((packOffset_add_le L j j.isLt).trans ((Nat.le_add_right _ _).trans hfit.le))))
    (by simpa only [tailSlice, hld.tail] using hfit) hoth p

/-- An `AdapterRel` over `packAdapters` bounds the backing host frontier by
`b + (u₁.addressSpaces (.inr tHost)).frontier` where `b = x₀.regs regs.rTail`. -/
theorem packAdapters_host_frontier_le {b : ℕ} {x₀ u₂ : Data ι r_p} {u₁ : Data (Fin k ⊕ ι) r_c}
    (hT : x₀.regs regs.rTail = b)
    (hv : AdaptersValid (packAdapters tHost sf hfix hhost φ regs other) regs.regMap x₀.regs)
    (hrel : AdapterRel (packAdapters tHost sf hfix hhost φ regs other) regs.regMap x₀ u₁ u₂) :
    (u₂.addressSpaces tHost).frontier ≤ b + (u₁.addressSpaces (.inr tHost)).frontier :=
  (tailSlice_rel_facts (ad := packAdapters tHost sf hfix hhost φ regs other) (p := Sum.inr tHost)
    (t := tHost) (hcompat := le_rfl) (φ := φ) (rB := regs.rTail) (rTmp := regs.rTmp)
    (hbt := regs.slot_ne (by omega)) (dite_eq_left rfl) hv hT hrel).fr_le

/-- An `AdapterRel` over `packAdapters` preserves the `k`-word header on `tHost`, exposes every
prefix slice and the suffix slice, and keeps every `.readOnly` prefix slice unchanged. -/
theorem packAdapters_host_exit {L : Fin k → ℕ} {x₀ y₂ : Data ι r_p} {y₁ : Data (Fin k ⊕ ι) r_c}
    (hld : regs.Loaded L x₀.regs)
    (hv : AdaptersValid (packAdapters tHost sf hfix hhost φ regs other) regs.regMap x₀.regs)
    (hoth_tgt : ∀ i hi, (other i hi).target = i) (hhdr : HasPackHeader L (x₀.addressSpaces tHost))
    (hrel : AdapterRel (packAdapters tHost sf hfix hhost φ regs other) regs.regMap x₀ y₁ y₂) :
    HasPackHeader L (y₂.addressSpaces tHost) ∧
      (∀ j : Fin k, (y₂.addressSpaces tHost).slice (packOffset L j.val) (L j) =
        y₁.addressSpaces (.inl j)) ∧
      (∀ j : Fin k, sf j = .readOnly →
        (y₂.addressSpaces tHost).slice (packOffset L j.val) (L j) =
          (x₀.addressSpaces tHost).slice (packOffset L j.val) (L j)) ∧
      (y₂.addressSpaces tHost).slice (packOffset L k)
        ((y₂.addressSpaces tHost).frontier - packOffset L k) = y₁.addressSpaces (.inr tHost) := by
  have htf := tailSlice_rel_facts (ad := packAdapters tHost sf hfix hhost φ regs other)
    (p := Sum.inr tHost) (t := tHost) (hcompat := le_rfl) (φ := φ) (rB := regs.rTail)
    (rTmp := regs.rTmp) (hbt := regs.slot_ne (by omega)) (dite_eq_left rfl) hv hld.tail hrel
  have hmem (j : Fin k) : (y₂.addressSpaces tHost).mem j.val = L j :=
    (hrel.frame.unowned_mem_eq tHost j.val fun p _ =>
      packAdapters_cases (fun _ a => a.target = tHost → ¬a.owns x₀.regs j.val)
        (fun j' _ ho => Nat.not_le_of_lt
          (j.isLt.trans_le (packOffset_mono L (Nat.zero_le j'.val))) (hld.base j' ▸ ho.1))
        (fun _ ho => Nat.not_le_of_lt
          (j.isLt.trans_le (packOffset_mono L (Nat.zero_le k))) (hld.tail ▸ ho))
        (fun i hi ht _ => hi ((hoth_tgt i hi).symm.trans ht)) p).trans (hhdr.2 j)
  refine ⟨⟨htf.le_fr, hmem⟩, fun j => ?_, fun j hro => ?_, htf.slice_eq⟩
  · have hyB := (hrel.frame.param_regs_eq hv (.inl j) (Set.mem_insert _ _)).trans (hld.base j)
    have hyL :=
      (hrel.frame.param_regs_eq hv (.inl j) (Set.mem_insert_of_mem _ rfl)).trans (hld.len j)
    simpa only [packAdapters, fixedSlice, hyB, hyL] using hrel.views_eq (.inl j)
  · have hle := packOffset_add_le L j j.isLt
    have ⟨h0, h1⟩ := And.intro hhdr.1 htf.le_fr
    refine AddressSpace.ext (hrel.frame.width_eq tHost)
      ((Nat.min_eq_left (by omega)).trans (Nat.min_eq_left (by omega)).symm) (funext fun u => ?_)
    by_cases hu : u < L j
    · refine (ite_eq_left ⟨hu, by omega⟩).trans
        (Eq.trans ?_ (ite_eq_left ⟨hu, by omega⟩).symm)
      refine hrel.frame.unowned_mem_eq tHost (packOffset L j.val + u) fun p hw ht hown => ?_
      rcases eq_or_ne p (.inl j) with rfl | hne
      · simp only [Sum.elim_inl, hro, AddressSpaceMode.canWrite, Bool.false_eq_true] at hw
      · exact hv.region_disjoint p (.inl j) hne hw ht _ ⟨hown,
          (hld.base j).trans_le (Nat.le_add_right _ _),
          (Nat.add_lt_add_left hu _).trans_eq (congrArg₂ (· + ·) (hld.base j) (hld.len j)).symm⟩
    · exact (ite_eq_right fun h => hu h.1).trans (ite_eq_right fun h => hu h.1).symm

/-- Introduce `AdapterRel` for `packAdapters` at `x₀` from host-slice and `other` hypotheses. -/
theorem packAdapters_entry {L : Fin k → ℕ} {x₀ : Data ι r_p} {x₁ : Data (Fin k ⊕ ι) r_c}
    (hld : regs.Loaded L x₀.regs) (hfr : packOffset L k ≤ (x₀.addressSpaces tHost).frontier)
    (hregs : ∀ c, x₀.regs (regs.regMap c) = x₁.regs c)
    (hpre : ∀ j : Fin k, (x₀.addressSpaces tHost).slice (packOffset L j.val) (L j) =
      x₁.addressSpaces (.inl j))
    (htail : (x₀.addressSpaces tHost).slice (packOffset L k)
      ((x₀.addressSpaces tHost).frontier - packOffset L k) = x₁.addressSpaces (.inr tHost))
    (hoth_v : ∀ i hi, (other i hi).view x₀ = x₁.addressSpaces (.inr i))
    (hoth_inv : ∀ i hi, (other i hi).inv x₀) :
    AdapterRel (packAdapters tHost sf hfix hhost φ regs other) regs.regMap x₀ x₁ x₀ :=
  AdapterRel.entry hregs
    (packAdapters_cases (fun p a => a.view x₀ = x₁.addressSpaces p)
      (fun j => by simpa only [fixedSlice, hld.base, hld.len] using hpre j)
      (by simpa only [tailSlice, hld.tail] using htail) hoth_v)
    (packAdapters_cases (fun _ a => a.inv x₀)
      (fun j => Or.inr ((congrArg₂ (· + ·) (hld.base j) (hld.len j)).trans_le
        ((packOffset_add_le L j j.isLt).trans hfr)))
      (by simpa only [tailSlice, hld.tail] using hfr) hoth_inv)

end PackAdapters

/-! ## Header-loading prologue and wrapped call -/

private abbrev packLoadStep {k r_c r_p : ℕ} (regs : PackRegs k r_c r_p) (L : Fin k → ℕ)
    (rv : Fin r_p → ℕ) (i : Fin k) : Fin r_p → ℕ :=
  update (update (update rv (regs.rLen i) (L i)) (regs.rBase i) (packOffset L i.val))
    (regs.rBound (i.val + 1)) (packOffset L (i.val + 1))

private abbrev packLoadedRegs {k r_c r_p : ℕ} (regs : PackRegs k r_c r_p) (L : Fin k → ℕ) :=
  Fin.foldl k (packLoadStep regs L) (fun _ => 0)

private theorem packLoad_inv {k r_c r_p : ℕ} (regs : PackRegs k r_c r_p) (L : Fin k → ℕ)
    {m : ℕ} (hm : m ≤ k) :
    let rv := Fin.foldl m (fun rv i => packLoadStep regs L rv ⟨i.val, i.isLt.trans_le hm⟩)
      (fun _ => 0)
    (∀ j : Fin k, j.val < m → rv (regs.rBase j) = packOffset L j.val ∧ rv (regs.rLen j) = L j) ∧
      rv (regs.rBound m) = (if m = 0 then 0 else packOffset L m) ∧
      ∀ c : Fin r_c, rv (regs.regMap c) = 0 := by
  induction m with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl, fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨hp, _, hc⟩ := ih (Nat.le_of_succ_le hm)
    dsimp only at hp hc ⊢
    rw [Fin.foldl_succ_last]
    dsimp only [Fin.val_last, Fin.val_castSucc]
    refine ⟨fun j hj => ?_, (update_self _ _ _).trans (ite_eq_right (Nat.succ_ne_zero m)).symm,
      fun c => (update3_of_ne (regs.slot_ne (by omega)) (regs.slot_ne (by omega))
        (regs.slot_ne (by split_ifs <;> omega))).trans (hc c)⟩
    have hnb : regs.rBase j ≠ regs.rBound (m + 1) := regs.slot_ne (by split_ifs <;> omega)
    have hnl : regs.rLen j ≠ regs.rBound (m + 1) := regs.slot_ne (by split_ifs <;> omega)
    rcases eq_or_ne j.val m with he | hne
    · obtain rfl : j = ⟨m, hm⟩ := Fin.ext he
      exact ⟨(update_of_ne hnb _ _).trans (update_self _ _ _),
        (update_of_ne hnl _ _).trans
          ((update_of_ne (regs.slot_ne (by omega)) _ _).trans (update_self _ _ _))⟩
    · exact ⟨(update3_of_ne (regs.slot_ne (by omega))
          (regs.slot_ne fun h => hne (Nat.add_left_cancel h)) hnb).trans (hp j (by omega)).1,
        (update3_of_ne (regs.slot_ne fun h => hne (Nat.add_left_cancel h))
          (regs.slot_ne (by omega)) hnl).trans (hp j (by omega)).2⟩

private theorem packLoadedRegs_spec {k r_c r_p : ℕ} (regs : PackRegs k r_c r_p)
    (L : Fin k → ℕ) :
    regs.Loaded L (packLoadedRegs regs L) ∧
      ∀ c : Fin r_c, packLoadedRegs regs L (regs.regMap c) = 0 := by
  obtain ⟨hp, hb, hc⟩ := packLoad_inv regs L (le_rfl : k ≤ k)
  rw [show regs.rBound k = regs.rTail from
    congrArg regs.slot (Fin.ext (ite_eq_right (Nat.lt_irrefl k)))] at hb
  refine ⟨⟨fun i => (hp i i.isLt).1, fun i => (hp i i.isLt).2, ?_⟩, hc⟩
  cases k with
  | zero => exact hb
  | succ _ => exact hb.trans (ite_eq_right (Nat.succ_ne_zero _))

section PackPrologue

variable {k : ℕ} {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p : ℕ}
  (tHost : ι) (φ : exactAdditive.Simulates B) (regs : PackRegs k r_c r_p)

private def packPrologueStep (i : Fin k) : Code σ B r_p :=
  let prep : Code σ B r_p :=
    if i.val = 0 then
      .seq (.op (.load (regs.rLen i) tHost (regs.rBase i))) (.op (.const (regs.rBase i) k))
    else
      .seq (.op (.const (regs.rLen i) i.val)) (.op (.load (regs.rLen i) tHost (regs.rLen i)))
  .seq prep (.op (exactAddOp φ (regs.rBound (i.val + 1)) (regs.rBase i) (regs.rLen i)))

/-- `3 * k`-instruction prologue loading `[0, k)` of `tHost` into `rBase`, `rLen`, and `rTail`
(executed from `Data.init st₂` in `packWithHeaderWrappedSim`, preserving callee zeros). -/
def packPrologue : Code σ B r_p :=
  Fin.foldl k (fun c i => .seq c (packPrologueStep tHost φ regs i)) .skip

/-- `packPrologue` assembles to exactly `3 * k` instructions (`0` at `k = 0`, `3` at `k = 1`). -/
@[simp] theorem packPrologue_size : (packPrologue (σ := σ) tHost φ regs).size = 3 * k := by
  rw [packPrologue]
  exact foldl_invariant (n := k) (fun m (c : Code σ B r_p) => c.size = 3 * m)
    (fun c i => .seq c (packPrologueStep (σ := σ) tHost φ regs i)) Code.skip rfl fun _ _ hc => by
    dsimp only [packPrologueStep]
    split_ifs <;> simp only [Cslib.Program.Code.size] <;> omega

private theorem packPrologue_exec_eq [DecidableEq ι] {w : ℕ} {L : Fin k → ℕ}
    {st₂ : AddressSpaceStore ι} (hhdr : HasPackHeader L (st₂ tHost))
    (hfit : Fits w (packOffset L k)) {m : ℕ} (hm : m ≤ k) :
    CodeExecPeak w (Fin.foldl m (fun c i =>
        .seq c (packPrologueStep (σ := σ) tHost φ regs ⟨i.val, i.isLt.trans_le hm⟩)) .skip)
      (.init st₂) (fun y pk =>
        y = ⟨Fin.foldl m (fun rv i => packLoadStep regs L rv ⟨i.val, i.isLt.trans_le hm⟩)
          (fun _ => 0), st₂⟩ ∧ ∀ t, pk t = (st₂ t).frontier) (3 * m) := by
  have hk_le : k ≤ packOffset L k := packOffset_mono L (Nat.zero_le k)
  induction m with
  | zero => exact .skip ⟨rfl, fun _ => rfl⟩
  | succ m ih =>
    have hmlt : m < (st₂ tHost).frontier := Nat.lt_of_lt_of_le hm (hk_le.trans hhdr.1)
    have hadd : packOffset L m + L ⟨m, hm⟩ ≤ packOffset L k := packOffset_add_le L ⟨m, hm⟩ hm
    have hsucc : packOffset L (m + 1) = packOffset L m + L ⟨m, hm⟩ :=
      packOffset_succ_fin L ⟨m, hm⟩
    simp only [Fin.foldl_succ_last, Fin.val_last, Fin.val_castSucc]
    refine (ih (Nat.le_of_succ_le hm)).seq_eq_same (fun _ => le_rfl) ?_
    let i : Fin k := ⟨m, hm⟩
    let y : Data ι r_p := ⟨Fin.foldl m
      (fun rv j => packLoadStep regs L rv ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hm)⟩)
      (fun _ => 0), st₂⟩
    have hmm : (st₂ tHost).mem m = L i := hhdr.2 i
    have hfitL : Fits w (L i) := show Fits w (L ⟨m, hm⟩) by fits
    have hload {z : Data ι r_p} {a : Fin r_p} (ha : z.regs a = m) (has : z.addressSpaces = st₂) :
        CodeExecPeak (σ := σ) (B := B) w (.op (.load (regs.rLen i) tHost a)) z
          (fun u pk => u = z.set (regs.rLen i) (L i) ∧ ∀ t, pk t = (st₂ t).frontier) 1 := by
      simpa only [ha, has, hmm] using CodeExecPeak.load (σ := σ) (B := B) (x := z)
        (d := regs.rLen i) (a := a) (t := tHost) (by rwa [ha, has]) (by rwa [ha, has, hmm])
    obtain ⟨_, hbnd, _⟩ := packLoad_inv regs L (Nat.le_of_succ_le hm)
    have hbe : regs.rBound m = regs.rBase i := congrArg regs.slot (Fin.ext (ite_eq_left hm))
    have hyb : y.regs (regs.rBase i) = if m = 0 then 0 else packOffset L m :=
      (congrArg y.regs hbe).symm.trans hbnd
    have hprep : CodeExecPeak (σ := σ) (B := B) w
        (if m = 0 then
          .seq (.op (.load (regs.rLen i) tHost (regs.rBase i))) (.op (.const (regs.rBase i) k))
        else .seq (.op (.const (regs.rLen i) m)) (.op (.load (regs.rLen i) tHost (regs.rLen i))))
        y (fun z pk => z = (y.set (regs.rLen i) (L i)).set (regs.rBase i) (packOffset L m) ∧
          ∀ t, pk t = (st₂ t).frontier) 2 := by
      by_cases hm0 : m = 0
      · subst hm0
        rw [ite_eq_left rfl] at hyb ⊢
        exact (hload hyb rfl).seq_eq_same (fun _ => le_rfl) (CodeExecPeak.const (by fits))
      · rw [ite_eq_right hm0] at hyb ⊢
        have hrb : update y.regs (regs.rLen i) (L i) (regs.rBase i) = packOffset L m :=
          (update_of_ne (regs.slot_ne (by omega)) _ _).trans hyb
        have heq : (y.set (regs.rLen i) m).set (regs.rLen i) (L i) =
            (y.set (regs.rLen i) (L i)).set (regs.rBase i) (packOffset L m) := Data.ext
          (by simp only [Data.set, Function.update_idem, ← hrb, Function.update_eq_self]) rfl
        exact (CodeExecPeak.const (by fits)).seq_eq_same (fun _ => le_rfl)
          (heq ▸ hload (update_self _ _ _) rfl)
    exact hprep.seq_eq_same (fun _ => le_rfl) (exactAdd_execPeak φ
      ((congrArg₂ (· + ·) (update_self _ _ _)
        ((update_of_ne (regs.slot_ne (by omega)) _ _).trans (update_self _ _ _))).trans hsucc.symm)
      (by fits))

end PackPrologue

/-- Exit-store relation established by `packWithHeaderWrappedSim` on backing port `tHost` with
prefix signature `sf`, header lengths `L`, and initial caller store `st₀`. -/
structure PackExitRel {k : ℕ} {ι : Type*} (tHost : ι) (sf : AddressSpaceSig (Fin k))
    (L : Fin k → ℕ) (st₀ : AddressSpaceStore ι) (fin₁ : AddressSpaceStore (Fin k ⊕ ι))
    (fin₂ : AddressSpaceStore ι) : Prop where
  /-- `fin₂ tHost` still carries the `k`-word header `L` at `[0, k)`. -/
  header : HasPackHeader L (fin₂ tHost)
  /-- Every caller address space retains its initial cell width. -/
  width_eq : ∀ t, (fin₂ t).width = (st₀ t).width
  /-- Every caller address space remains bounded when it starts bounded. -/
  bounded : ∀ t, (st₀ t).Bounded → (fin₂ t).Bounded
  /-- Each prefix slice of `fin₂ tHost` equals `fin₁ (.inl j)`. -/
  prefix_eq : ∀ j : Fin k, (fin₂ tHost).slice (packOffset L j.val) (L j) = fin₁ (.inl j)
  /-- Every `.readOnly` prefix slice is unchanged from `st₀ tHost`. -/
  prefix_preserved : ∀ j : Fin k, sf j = .readOnly →
    (fin₂ tHost).slice (packOffset L j.val) (L j) = (st₀ tHost).slice (packOffset L j.val) (L j)
  /-- The suffix slice of `fin₂ tHost` equals `fin₁ (.inr tHost)`. -/
  tail_eq : (fin₂ tHost).slice (packOffset L k) ((fin₂ tHost).frontier - packOffset L k) =
    fin₁ (.inr tHost)
  /-- Every caller port other than `tHost` equals the corresponding callee port. -/
  other_eq : ∀ i, i ≠ tHost → fin₂ i = fin₁ (.inr i)

/-- Dropping `packOffset L k` cells from `fin₂ tHost` equals `fin₁ (.inr tHost)` when bounded. -/
theorem PackExitRel.dropBank_eq {k : ℕ} {ι : Type*} {tHost : ι} {sf : AddressSpaceSig (Fin k)}
    {L : Fin k → ℕ} {st₀ fin₂ : AddressSpaceStore ι} {fin₁ : AddressSpaceStore (Fin k ⊕ ι)}
    (h : PackExitRel tHost sf L st₀ fin₁ fin₂) (hbd : (st₀ tHost).Bounded) :
    dropBank (packOffset L k) (fin₂ tHost) = fin₁ (.inr tHost) :=
  (slice_eq_dropBank (packOffset L k) (h.bounded tHost hbd).2).symm.trans h.tail_eq

/-- When `st₀ tHost` is bounded, `fin₂ tHost` is `packBank` of the callee prefix and tail banks. -/
theorem PackExitRel.host_eq_packBank {k : ℕ} {ι : Type*} {tHost : ι} {sf : AddressSpaceSig (Fin k)}
    {L : Fin k → ℕ} {st₀ fin₂ : AddressSpaceStore ι} {fin₁ : AddressSpaceStore (Fin k ⊕ ι)}
    (h : PackExitRel tHost sf L st₀ fin₁ fin₂) (hbd : (st₀ tHost).Bounded) :
    fin₂ tHost = packBank (fun j => fin₁ (.inl j)) (fin₁ (.inr tHost)) := by
  rw [← funext h.prefix_eq, ← h.dropBank_eq hbd, packBank_slice_dropBank h.header]

section PackWithHeader

variable {k : ℕ} {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p : ℕ}
  (w : ℕ) (L : Fin k → ℕ) (tHost : ι) (sf : AddressSpaceSig (Fin k))
  (hfix : ∀ j, sf j ≤ .readWrite .fixed) (hhost : ∀ j, sf j ≤ σ tHost)
  (φ : exactAdditive.Simulates B) (regs : PackRegs k r_c r_p)

/-- Wrap `code` over `Sum.elim sf σ` with `packPrologue` and `passthrough` on non-host ports. -/
@[expose] def packWithHeader (code : Code (Sum.elim sf σ) B r_c) : Code σ B r_p :=
  .seq (packPrologue tHost φ regs)
    (packBody tHost sf hfix hhost φ regs (fun i _ => passthrough i (σ i) le_rfl B r_p) code)

/-- `packWithHeader` preserves `¬ReadsWidth`. -/
theorem packWithHeader_not_readsWidth {code : Code (Sum.elim sf σ) B r_c} (hc : ¬code.ReadsWidth) :
    ¬(packWithHeader tHost sf hfix hhost φ regs code).ReadsWidth := by
  simp only [packWithHeader, packPrologue, Code.readsWidth_seq, not_or]
  refine ⟨foldl_invariant (n := k) (fun _ (c : Code σ B r_p) => ¬c.ReadsWidth)
      (fun c i => .seq c (packPrologueStep (σ := σ) tHost φ regs i)) Code.skip
      Code.readsWidth_skip fun _ _ ih => by
      dsimp only [packPrologueStep]
      split_ifs <;> simp only [Code.readsWidth_seq, Code.readsWidth_op, not_or] <;>
        exact ⟨ih, ⟨id, id⟩, not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩⟩,
    packBody_not_readsWidth tHost sf hfix hhost φ regs _
      (fun _ _ => AddressSpaceAdapter.passthrough_notReadsWidth ..) hc⟩

private abbrev passAd :=
  packAdapters tHost sf hfix hhost φ regs (fun i _ => passthrough i (σ i) le_rfl B r_p)

private theorem packWithHeader_valid :
    AdaptersValid (passAd tHost sf hfix hhost φ regs) regs.regMap (packLoadedRegs regs L) :=
  packAdapters_valid tHost sf hfix hhost φ regs _ (packLoadedRegs_spec regs L).1
    (fun _ _ => rfl) (fun _ _ _ => False.elim) (fun _ _ _ => False.elim)

private theorem packWithHeader_peak {st₂ : AddressSpaceStore ι}
    {u₁ : Data (Fin k ⊕ ι) r_c} {u₂ : Data ι r_p}
    (hr : AdapterRel (passAd tHost sf hfix hhost φ regs) regs.regMap
      ⟨packLoadedRegs regs L, st₂⟩ u₁ u₂) :
    (fun t => (u₂.addressSpaces t).frontier) ≤ fun t =>
      if t = tHost then packOffset L k + (u₁.addressSpaces (.inr tHost)).frontier
      else (u₁.addressSpaces (.inr t)).frontier :=
  le_hostPeak tHost
    (packAdapters_host_frontier_le tHost sf hfix hhost φ regs _ (packLoadedRegs_spec regs L).1.tail
      (packWithHeader_valid L tHost sf hfix hhost φ regs) hr)
    (fun t ht => (congrArg (·.frontier) (show u₂.addressSpaces t = u₁.addressSpaces (.inr t)
      by simpa only [passAd, packAdapters, ht, ↓reduceDIte, passthrough]
        using hr.views_eq (.inr t))).le)

variable (code : Code (Sum.elim sf σ) B r_c)
  {st₁ : AddressSpaceStore (Fin k ⊕ ι)} {st₂ : AddressSpaceStore ι}
  (hhdr : HasPackHeader L (st₂ tHost)) (hfit : Fits w (packOffset L k))
  (hpre : ∀ j : Fin k, (st₂ tHost).slice (packOffset L j.val) (L j) = st₁ (.inl j))
  (htail : (st₂ tHost).slice (packOffset L k) ((st₂ tHost).frontier - packOffset L k) =
    st₁ (.inr tHost))
  (hother : ∀ i, i ≠ tHost → st₂ i = st₁ (.inr i))

/-- Computable `WrappedSim` for `packWithHeader` from `State.init st₂` (`cPre = 3 * k`,
`pkPre = fun t => (st₂ t).frontier`, `sim.c = 3`, `sim.q = 0`, `sim.cHalt = 1`,
`sim.peakOk = fun pk => Fits w (packOffset L k + pk (.inr tHost))`,
`sim.ExitRel = PackExitRel tHost sf L st₂`). -/
@[expose] def packWithHeaderWrappedSim :
    WrappedSim w w code.program
      (packWithHeader tHost sf hfix hhost φ regs code).program (.init st₁) (.init st₂) :=
  let x₀ : Data ι r_p := ⟨Fin.foldl k (fun rv i =>
    update (update (update rv (regs.rLen i) (L i)) (regs.rBase i) (packOffset L i.val))
      (regs.slot ⟨if i.val + 1 < k then r_c + (i.val + 1) else r_c + 2 * k, by split_ifs <;> omega⟩)
      (packOffset L (i.val + 1))) (fun _ => 0), st₂⟩
  let ad := packAdapters tHost sf hfix hhost φ regs (fun i _ => passthrough i (σ i) le_rfl B r_p)
  let cw := packWithHeader tHost sf hfix hhost φ regs code
  let hp0 : Contains cw.program 0 (cw.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  let MS := adapterMacroSound ad regs.regMap x₀ w 3 (by decide)
    (packAdapters_maxSteps tHost sf hfix hhost φ regs _ fun _ _ => show 1 ≤ 3 by decide)
    (by exact packWithHeader_valid L tHost sf hfix hhost φ regs)
    (fun pk t => if t = tHost then packOffset L k + pk (.inr tHost) else pk (.inr t))
    (fun _ _ h => by exact hostPeak_le tHost (Nat.add_le_add_left (h _) _) fun t _ => h (.inr t))
    (fun hr => by exact packWithHeader_peak L tHost sf hfix hhost φ regs hr)
  let S := MS.toSubprogSim (code := code) (p₂ := cw.program)
    (pc₂ := (packPrologue (σ := σ) tHost φ regs).size)
    (by simpa only [Nat.zero_add, packBody, ad] using contains_seq_right hp0)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
  let hhr : ∀ {pk : Fin k ⊕ ι → ℕ}, Fits w (packOffset L k + pk (.inr tHost)) → S.peakOk pk :=
    fun hok => by
      exact packAdapters_headroom tHost sf hfix hhost φ regs _
        (packLoadedRegs_spec regs L).1 hok (fun _ _ => trivial)
  let S' := S.toStepSim 1 (PackExitRel tHost sf L st₂) fun {_ y₂} hex _ hfr => by
    obtain ⟨hhdr', hpre', hro', htail'⟩ := packAdapters_host_exit tHost sf hfix hhost φ regs _
      (packLoadedRegs_spec regs L).1 (packWithHeader_valid L tHost sf hfix hhost φ regs)
      (fun _ _ => rfl) hhdr hex
    have hh : (cw.assemble 0 ++ [.halt])[cw.size]? = some .halt :=
      cw.length_assemble 0 ▸ List.getElem?_concat_length
    exact ⟨y₂.addressSpaces, .halt hh ⟨rfl, hfr⟩, hhdr', hex.frame.width_eq, hex.frame.bounded,
      hpre', hro', htail', fun i hi => by
        simpa only [ad, packAdapters, hi, ↓reduceDIte, passthrough] using hex.views_eq (.inr i)⟩
  { sim :=
      { S' with
        peakOk := fun pk => Fits w (packOffset L k + pk (.inr tHost))
        peakOk_anti := fun hfg hg =>
          Nat.lt_of_le_of_lt (Nat.add_le_add_left (hfg (.inr tHost)) _) hg
        cHalt := 1
        det_step := fun hrel hs hok => S.det_step hrel hs (hhr hok)
        rand_step := fun hrel hpc hfit' hok => S.rand_step hrel hpc hfit' (hhr hok)
        halt_step := fun hrel hs hok => S'.halt_step hrel hs (hhr hok) }
    cPre := 3 * k
    pkPre := fun t => (st₂ t).frontier
    prologue := by
      obtain ⟨_, _, n, hn, _, ⟨rfl, hpk⟩, hdr⟩ := DetReach.of_codeExecPeak
        (packPrologue_exec_eq (σ := σ) tHost φ regs hhdr hfit (m := k) le_rfl) hp0.append_left
      obtain ⟨hld, hc⟩ := packLoadedRegs_spec regs L
      rw [Nat.zero_add] at hdr
      exact ⟨⟨(packPrologue (σ := σ) tHost φ regs).size, x₀⟩, n, hn,
        hdr.mono_peak (fun t => (hpk t).le),
        MS.blockRel_entry (packAdapters_entry tHost sf hfix hhost φ regs _ hld hhdr.1 hc
          hpre htail hother (fun _ _ => trivial))⟩ }

/-- The simulation inside `packWithHeaderWrappedSim` satisfies `StepSimCore.IsSingleRand`. -/
theorem packWithHeader_isSingleRand :
    (packWithHeaderWrappedSim w L tHost sf hfix hhost φ regs code hhdr hfit hpre htail
      hother).sim.IsSingleRand := by
  intro _ _ _ _ hrel hpc hfit' hok
  let cw := packWithHeader tHost sf hfix hhost φ regs code
  have hv := packWithHeader_valid L tHost sf hfix hhost φ regs
  have hp0 : Contains cw.program 0 (cw.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  have hc := contains_seq_right hp0
  rw [Nat.zero_add, packBody] at hc
  exact (adapterMacroSound (passAd tHost sf hfix hhost φ regs) regs.regMap
      ⟨packLoadedRegs regs L, st₂⟩ w 3 (by decide)
      (packAdapters_maxSteps tHost sf hfix hhost φ regs _ fun _ _ => show 1 ≤ 3 by decide) hv
      (fun pk t => if t = tHost then packOffset L k + pk (.inr tHost) else pk (.inr t))
      (fun _ _ h => hostPeak_le tHost (Nat.add_le_add_left (h _) _) fun t _ => h (.inr t))
      (fun hr => packWithHeader_peak L tHost sf hfix hhost φ regs hr)).toSubprogSim_isSingleRand
    hc (fun _ _ => trivial) (fun _ _ _ => trivial)
    (adapterMacro_singleRand (dilation := 3) (passAd tHost sf hfix hhost φ regs) regs.regMap
      (by decide) hv (fun hr => packWithHeader_peak L tHost sf hfix hhost φ regs hr))
    hrel hpc hfit' (packAdapters_headroom tHost sf hfix hhost φ regs _
      (packLoadedRegs_spec regs L).1 hok fun _ _ => trivial)

end PackWithHeader

/-! ## Single-prefix initialization -/

private theorem packInit_bank_eq {b pre : AddressSpace} {sw initFr : ℕ}
    (hbd : b.Bounded) (hw : b.width = sw) (hfr1 : 1 ≤ b.frontier)
    (hslice : b.slice 1 (b.frontier - 1) =
      prependBank (fun j : Fin pre.frontier => pre.mem j.val) ⟨sw, initFr, fun _ => 0⟩) :
    (⟨b.width, b.frontier, update b.mem 0 pre.frontier⟩ : AddressSpace) =
      packBank (fun _ : Fin 1 => pre) ⟨sw, initFr, fun _ => 0⟩ := by
  have hdrop := (slice_eq_dropBank 1 hbd.2).symm.trans hslice
  have hfr : b.frontier - 1 = initFr + pre.frontier := congrArg (·.frontier) hdrop
  refine AddressSpace.ext hw (show b.frontier = initFr + (1 + pre.frontier) by omega) (funext fun
    | 0 => (update_self 0 pre.frontier b.mem).trans
        ((hasPackHeader_packBank (fun _ : Fin 1 => pre) ⟨sw, initFr, fun _ => 0⟩).2 0).symm
    | i + 1 => by
      have hm : b.mem (i + 1) = _ := congrFun (congrArg AddressSpace.mem hdrop) i
      simp only [update_of_ne (Nat.succ_ne_zero i), hm, packBank, prependBank, prependMem,
        Fin.foldl_succ, Fin.foldl_zero, packOffset, Nat.add_sub_cancel]
      split_ifs <;> first | rfl | omega)

section PackInit

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r_c r_p : ℕ}
  (tHost : ι) (rm : ResizeMode) (ht : .readWrite rm ≤ σ tHost)
  (φ : exactAdditive.Simulates B) (regs : PackRegs 1 r_c r_p)

private abbrev initTailAd : ∀ _ : Unit, AddressSpaceAdapter σ (.readWrite rm) B r_p :=
  fun _ => tailSlice tHost (.readWrite rm) ht φ (regs.rBase 0) regs.rTmp (regs.slot_ne (by omega))

private abbrev initReserve : Code σ B r_p :=
  if h : rm = .full then .op (.grow regs.rTmp tHost (match ht with | ⟨_, hg, _⟩ => hg (h ▸ rfl)))
  else .skip

/-- Single-prefix (`k = 1`) initialization on `tHost` (`.readWrite rm ≤ σ tHost`): grows one header
cell in `ResizeMode.full` (skips in `ResizeMode.fixed`), sets `rBase 0 := 1`, runs `buildPre` via
`tailSlice` on `[1, frontier)` (keeping `regMap` inputs), stores `regMap rOut` at cell `0`
(assuming `rTail = 0`), sets `rLen 0` and `rTail := 1 + rLen 0`, and clears `regMap rOut`. -/
def packInitPrefix (buildPre : Code (fun _ : Unit => .readWrite rm) B r_c)
    (rOut : Fin r_c) : Code σ B r_p :=
  .seq (.seq (initReserve tHost rm ht regs) (.op (.const (regs.rBase 0) 1))) <|
  .seq ((adapterMacro (initTailAd tHost rm ht φ regs) regs.regMap).compileCode buildPre) <|
  .seq (.op (.store tHost (ht.1 rfl) regs.rTail (regs.regMap rOut))) <|
  .seq (.op (.copy (regs.rLen 0) (regs.regMap rOut))) <|
  .seq (.op (exactAddOp φ regs.rTail (regs.rBase 0) (regs.rLen 0))) <|
  .op (.const (regs.regMap rOut) 0)

/-- `packInitPrefix` preserves `¬ReadsWidth`. -/
theorem packInitPrefix_not_readsWidth {buildPre : Code (fun _ : Unit => .readWrite rm) B r_c}
    (rOut : Fin r_c) (hc : ¬buildPre.ReadsWidth) :
    ¬(packInitPrefix tHost rm ht φ regs buildPre rOut).ReadsWidth := by
  have hbody := adapterMacro_compileCode_not_readsWidth (adapters := initTailAd tHost rm ht φ regs)
    regs.regMap (fun _ => AddressSpaceAdapter.tailSlice_notReadsWidth ..) hc
  cases rm <;> simp only [packInitPrefix, initReserve, reduceCtorEq, ↓reduceDIte,
    Code.readsWidth_seq, Code.readsWidth_op, Code.readsWidth_skip, not_or, not_false_eq_true,
    true_and]
  · exact ⟨id, hbody, id, id, not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩, id⟩
  · exact ⟨⟨id, id⟩, hbody, id, id, not_readsWidth_exactAdditive φ ⟨.bin .add, by decide⟩, id⟩

private theorem packInit_reserve_exec {w sw initFr L : ℕ} {x : Data ι r_p}
    (hhost : x.addressSpaces tHost =
      ⟨sw, if rm = .full then initFr else 1 + L + initFr, fun _ => 0⟩)
    (hfit : Fits w (1 + if rm = .full then initFr else L + initFr)) :
    CodeExecPeak (σ := σ) (B := B) w
      (.seq (initReserve tHost rm ht regs) (.op (.const (regs.rBase 0) 1))) x (fun y pk =>
        y.addressSpaces tHost = ⟨sw, 1 + (if rm = .full then initFr else L + initFr), fun _ => 0⟩ ∧
        (∀ t, t ≠ tHost → y.addressSpaces t = x.addressSpaces t) ∧ y.regs (regs.rBase 0) = 1 ∧
        (∀ r, r ≠ regs.rBase 0 → r ≠ regs.rTmp → y.regs r = x.regs r) ∧
        ∀ t, pk t = (y.addressSpaces t).frontier) ((if rm = .full then 1 else 0) + 1) := by
  cases rm with
  | full =>
    simp only [initReserve, ↓reduceIte, ↓reduceDIte] at hhost hfit ⊢
    exact CodeExecPeak.grow_seq (by simpa only [hhost, Nat.add_comm] using hfit)
      ((CodeExecPeak.const (by fits)).mono (fun _ _ ⟨hz, hpk⟩ => hz ▸
        ⟨(update_self _ _ _).trans
            (hhost ▸ AddressSpace.ext rfl (Nat.add_comm _ 1) (Function.update_eq_self _ _)),
          fun _ h => update_of_ne h _ _, update_self _ _ _,
          fun _ h1 hm => (update_of_ne h1 _ _).trans (update_of_ne hm _ _), hpk⟩) le_rfl)
  | fixed =>
    simp only [initReserve, reduceCtorEq, ↓reduceIte, ↓reduceDIte] at hhost hfit ⊢
    exact (CodeExecPeak.skip ⟨rfl, fun _ => le_rfl⟩).seq_eq_le ((CodeExecPeak.const (by fits)).mono
      (fun _ _ ⟨hz, hpk⟩ => hz ▸ ⟨Nat.add_assoc 1 L initFr ▸ hhost, fun _ _ => rfl,
        update_self _ _ _, fun _ h1 _ => update_of_ne h1 _ _, hpk⟩) le_rfl)

private theorem packInit_epilogue_exec {w L : ℕ} (rOut : Fin r_c) {y : Data ι r_p}
    (hy1 : y.regs (regs.rBase 0) = 1) (hyT : y.regs regs.rTail = 0)
    (hyout : y.regs (regs.regMap rOut) = L) (hfr : 1 ≤ (y.addressSpaces tHost).frontier)
    (hfitSw : Fits (y.addressSpaces tHost).width L) (hfitL : Fits w (1 + L)) :
    CodeExecPeak (σ := σ) w
      (.seq (.op (.store tHost (ht.1 rfl) regs.rTail (regs.regMap rOut))) <|
        .seq (.op (.copy (regs.rLen 0) (regs.regMap rOut))) <|
        .seq (.op (exactAddOp φ regs.rTail (regs.rBase 0) (regs.rLen 0)))
          (.op (.const (regs.regMap rOut) 0)))
      y (fun z pk => z = (((y.write tHost 0 L).set (regs.rLen 0) L).set regs.rTail (1 + L)).set
          (regs.regMap rOut) 0 ∧ ∀ t, pk t = (y.addressSpaces t).frontier) 4 := by
  have hst := CodeExecPeak.store (σ := σ) (B := B) (w := w) (x := y) (t := tHost) (ht := ht.1 rfl)
    (a := regs.rTail) (s := regs.regMap rOut) (by omega) (hyout.symm ▸ hfitSw)
  rw [hyT, hyout] at hst
  have hcp := CodeExecPeak.copy (σ := σ) (B := B) (w := w) (x := y.write tHost 0 L)
    (d := regs.rLen 0) (s := regs.regMap rOut)
  rw [Data.write_regs, hyout] at hcp
  exact hst.seq_eq_same (fun t => (Data.write_frontier y tHost 0 L t).ge) <|
    hcp.seq_eq_same (fun _ => le_rfl) <|
    (exactAdd_execPeak φ (congrArg₂ (· + ·) ((update_of_ne (regs.slot_ne (by omega)) _ _).trans hy1)
      (update_self _ _ _)) hfitL).seq_eq_same (fun _ => le_rfl) <|
    (CodeExecPeak.const (fits_zero w)).mono
      (fun _ _ ⟨hz, hpk⟩ => ⟨hz, fun t => (hpk t).trans (Data.write_frontier y tHost 0 L t)⟩) le_rfl

/-- Zero-suffix-preserving `DetReach` spec for `packInitPrefix`: from a zero-filled `tHost` of
length `initFr` (`.full`) or `1 + pre.frontier + initFr` (`.fixed`) and `x.regs regs.rTail = 0`,
if `buildPre` writes `prependBank` of `pre` with `pre.frontier` in `rOut`, other callee registers
`0`, and peak `≤ pkPre` in at most `T_pre` steps, `packInitPrefix` finishes in at most
`3 * T_pre + (if rm = .full then 6 else 5)` steps with `packBank`, `regs.Loaded`, zeroed `regMap`,
and all other ports and registers outside `Set.range regs.slot` unchanged. -/
theorem packInitPrefix_detReach {w sw initFr pkPre T_pre pc₂ : ℕ}
    {buildPre : Code (fun _ : Unit => .readWrite rm) B r_c} (rOut : Fin r_c)
    {pre : AddressSpace} {p₂ : Program σ B r_p} {x : Data ι r_p}
    (hp₂ : Contains p₂ pc₂ ((packInitPrefix tHost rm ht φ regs buildPre rOut).assemble pc₂))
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
        y.regs = update (fun _ => 0) rOut pre.frontier ∧ pk () ≤ pkPre) T_pre) :
    ∃ z n, n ≤ 3 * T_pre + (if rm = .full then 6 else 5) ∧
      DetReach w p₂ (fun t => if t = tHost then 1 + pkPre else (x.addressSpaces t).frontier)
        ⟨pc₂, x⟩ ⟨pc₂ + (packInitPrefix tHost rm ht φ regs buildPre rOut).size, z⟩ n ∧
      z.addressSpaces tHost = packBank (fun _ : Fin 1 => pre) ⟨sw, initFr, fun _ => 0⟩ ∧
      (∀ t, t ≠ tHost → z.addressSpaces t = x.addressSpaces t) ∧
      regs.Loaded (fun _ : Fin 1 => pre.frontier) z.regs ∧
      (∀ c, z.regs (regs.regMap c) = 0) ∧ ∀ r, r ∉ Set.range regs.slot → z.regs r = x.regs r := by
  obtain ⟨_, _, ⟨_, rfl, hfh, _, hfpk⟩, hle⟩ := hbuild.program_halts.le_peak.exists_post
  have hstartLe : (if rm = .full then initFr else pre.frontier + initFr) ≤ pkPre :=
    (hle ()).1.trans hfpk
  have hpreLe : pre.frontier ≤ pkPre := (Nat.le_add_left _ initFr).trans
    ((congrArg (·.frontier) hfh).symm.trans_le ((hle ()).2.trans hfpk))
  obtain ⟨x₁, _, k₁, hk₁, _, ⟨hx₁h, hx₁o, hx₁1, hx₁k, hpk₁⟩, hdr₁⟩ := DetReach.of_codeExecPeak
    (packInit_reserve_exec (w := w) tHost rm ht regs hhost (by fits)) hp₂.append_left
  have hv : AdaptersValid (initTailAd tHost rm ht φ regs) regs.regMap x₁.regs :=
    ⟨regs.regMap_inj, fun _ _ => regs.slot_ne (by omega), fun _ _ => regs.slot_ne (by omega),
      fun _ _ _ hr => hr ▸ regs.slot_ne (by omega), fun _ _ hne => absurd rfl hne⟩
  have hpMid := contains_seq_right hp₂
  obtain ⟨_, y₂, _, k₂, hk₂, ⟨hy₁h, hy₁r, hpkb⟩, hrel₂, hdr₂⟩ :=
    (adapterMacroSound (initTailAd tHost rm ht φ regs) regs.regMap x₁ w 3 (by decide)
      (fun _ => le_rfl) hv
      (fun pk t => if t = tHost then 1 + pk () else (x.addressSpaces t).frontier)
      (fun _ _ h => hostPeak_le tHost (Nat.add_le_add_left (h ()) 1) (fun _ _ => le_rfl))
      (fun hr => le_hostPeak tHost (tailSlice_rel_facts (p := ()) rfl hv hx₁1 hr).fr_le fun t h =>
        by rw [hr.frame.untouched_addressSpaces t (fun _ _ e => h e.symm), hx₁o t h]))
      |>.compileCode_detReach hpMid.append_left (fun _ _ => trivial)
        (AdapterRel.entry (fun _ => hx₁k _ (regs.slot_ne (by omega)) (regs.slot_ne (by omega)))
          (fun () => by simp only [initTailAd, tailSlice, hx₁h, hx₁1, slice,
            Nat.add_sub_cancel_left, Nat.min_self, ite_self])
          (fun () => by simp only [initTailAd, tailSlice, hx₁h, hx₁1, Nat.le_add_right])) hbuild
        (fun _ pk ⟨_, _, hp⟩ () => by
          simpa only [initTailAd, tailSlice, hx₁1] using (show Fits w (1 + pk ()) by fits))
  dsimp only [adapterMacroSound] at hk₂ hdr₂
  have htf := tailSlice_rel_facts (p := ()) rfl hv hx₁1 hrel₂
  have hky (r) (h1 : r ∉ Set.range regs.regMap) (h2 : r ≠ regs.rBase 0) (h3 : r ≠ regs.rTmp) :=
    (hrel₂.frame.regs_eq r h1 (fun _ => h3)).trans (hx₁k r h2 h3)
  have hy₂T := (hky _ (fun ⟨_, hc⟩ => regs.slot_ne (by omega) hc) (regs.slot_ne (by omega))
    (regs.slot_ne (by omega))).trans hrTail
  have hy₂out := (hrel₂.regs_eq rOut).trans ((congrFun hy₁r rOut).trans (update_self _ _ _))
  have hy₂w := (hrel₂.frame.width_eq tHost).trans (congrArg (·.width) hx₁h)
  obtain ⟨_, _, k₃, hk₃, _, ⟨rfl, hpk₃⟩, hdr₃⟩ := DetReach.of_codeExecPeak
    (packInit_epilogue_exec (w := w) tHost rm ht φ regs rOut htf.reg_eq hy₂T hy₂out htf.le_fr
      (hy₂w.symm ▸ hfitSw) (by fits)) (contains_seq_right hpMid)
  have hdr₂' := hdr₂.mono_peak (hostPeak_le tHost (Nat.add_le_add_left hpkb 1) fun _ _ => le_rfl)
  have hdr := ((hdr₁.mono_peak fun t => (hpk₁ t).le.trans (hdr₂'.frontier_le_start t)).trans
    hdr₂').trans (hdr₃.mono_peak fun t => (hpk₃ t).le.trans (hdr₂'.frontier_le_end t))
  exact ⟨(((y₂.write tHost 0 pre.frontier).set (regs.rLen 0) pre.frontier).set
      regs.rTail (1 + pre.frontier)).set (regs.regMap rOut) 0, k₁ + k₂ + k₃,
    by cases rm <;> simp only [reduceCtorEq, ↓reduceIte] at hk₁ ⊢ <;> omega,
    by simpa only [packInitPrefix, Cslib.Program.Code.size, Nat.add_assoc] using hdr,
    (update_self tHost _ y₂.addressSpaces).trans (packInit_bank_eq (hrel₂.frame.bounded tHost
      (hx₁h ▸ ⟨fun _ _ => fits_zero sw, fun _ _ => rfl⟩)) hy₂w htf.le_fr (htf.slice_eq.trans hy₁h)),
    fun t hne => (Data.write_addressSpaces_ne y₂ hne 0 _).trans
      ((hrel₂.frame.untouched_addressSpaces t (fun _ _ h => hne h.symm)).trans (hx₁o t hne)),
    ⟨fun ⟨0, _⟩ => (update3_of_ne (regs.slot_ne (by omega)) (regs.slot_ne (by omega))
        (regs.slot_ne (by omega))).trans htf.reg_eq,
      fun ⟨0, _⟩ => (update_of_ne (regs.slot_ne (by omega)) _ _).trans
        ((update_of_ne (regs.slot_ne (by omega)) _ _).trans (update_self _ _ _)),
      (update_of_ne (regs.slot_ne (by omega)) _ _).trans (update_self _ _ _)⟩,
    fun c => if h : c = rOut then h ▸ update_self _ _ _ else
      (update3_of_ne (regs.slot_ne (by omega)) (regs.slot_ne (by omega))
        (regs.regMap_inj.ne h)).trans
        ((hrel₂.regs_eq c).trans ((congrFun hy₁r c).trans (update_of_ne h _ _))),
    fun r hr => (update3_of_ne (fun h => hr ⟨_, h.symm⟩) (fun h => hr ⟨_, h.symm⟩)
      (fun h => hr ⟨_, h.symm⟩)).trans (hky r (fun ⟨_, h⟩ => hr ⟨_, h⟩)
        (fun h => hr ⟨_, h.symm⟩) (fun h => hr ⟨_, h.symm⟩))⟩

end PackInit

end Cslib.WordRAM.AddressSpace

end

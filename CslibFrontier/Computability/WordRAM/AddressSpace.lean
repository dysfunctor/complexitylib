/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.WordRAM.MemorySlice

/-!
# Random-access word address spaces and capability modes

Each *address space* (`Cslib.WordRAM.AddressSpace`) is a zero-indexed, random-access array of
unsigned fixed-width natural-number cells. Algorithms can hold several separate address spaces with
distinct access permissions.

`Cslib.WordRAM.AddressSpace` is standalone storage decoupled from CPU parameters (register counts,
operation bases, and machine word widths) and completely independent of
`Cslib.DataStructure.StateTransitionSpec`. In particular, an address space's allocated length
`frontier` is not capped by `2 ^ width`. Narrow cell banks such as single-bit arrays can exceed
`2 ^ width` cells when indexed by a wider address register.

This module is original infrastructure for tracking issue `#13293`, consumed by the planned
`CslibFrontier/Computability/WordRAM/AddressSpace/` modules. It does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.ResizeMode`: resize policy for writable address spaces (`fixed` or `full`).
* `Cslib.WordRAM.AddressSpaceMode`: address space capability combining read-only access with
  writable resize modes.
* `Cslib.WordRAM.AddressSpaceMode.canWrite`, `Cslib.WordRAM.AddressSpaceMode.canGrow`,
  `Cslib.WordRAM.AddressSpaceMode.canShrink`: boolean capability predicates gating address space
  operations, inducing the `PartialOrder` instance on `AddressSpaceMode` (and pointwise `≤` on
  `AddressSpaceSig`).
* `Cslib.WordRAM.AddressSpace`: zero-indexed word array recording cell bit-width, allocated
  frontier, and backing map.
* `Cslib.WordRAM.AddressSpace.Bounded`: invariant that every live cell fits in `width` bits and
  every cell at or above `frontier` is zero, with no upper bound on `frontier`.
* `Cslib.WordRAM.AddressSpace.empty`, `Cslib.WordRAM.AddressSpace.ofList`,
  `Cslib.WordRAM.AddressSpace.toList`, `Cslib.WordRAM.AddressSpace.bitSpace`: address space
  constructors, list projection, and allocated bit space.
* `Cslib.WordRAM.AddressSpace.read?`, `Cslib.WordRAM.AddressSpace.write?`,
  `Cslib.WordRAM.AddressSpace.push?`, `Cslib.WordRAM.AddressSpace.pop?`,
  `Cslib.WordRAM.AddressSpace.slice`, `Cslib.WordRAM.AddressSpace.prependMem`,
  `Cslib.WordRAM.AddressSpace.prependBank`, `Cslib.WordRAM.AddressSpace.dropBank`,
  `Cslib.WordRAM.AddressSpace.appendWords`: pure bounds- and width-checked address space operations,
  contiguous slice extraction, prefix prepending and dropping, and suffix appending.
* `Cslib.WordRAM.AddressSpaceSig`, `Cslib.WordRAM.AddressSpaceStore`,
  `Cslib.WordRAM.AddressSpaceStore.Bounded`: indexed families of address space capabilities and
  address spaces.

## Main results

* `Cslib.WordRAM.AddressSpace.ext_of_zero_above`: two address spaces zero at and above their
  frontiers that agree on width, frontier, and live cells are equal.
* `Cslib.WordRAM.AddressSpace.bounded_ofList_iff`, `Cslib.WordRAM.AddressSpace.toList_ofList`,
  `Cslib.WordRAM.AddressSpace.ofList_toList`: boundedness characterization for `ofList` and
  round-trip correspondence between `List ℕ` and zero-above-frontier address spaces of a given
  width.
* `Cslib.WordRAM.AddressSpace.Bounded.write?`, `Cslib.WordRAM.AddressSpace.Bounded.push?`,
  `Cslib.WordRAM.AddressSpace.Bounded.pop?`, `Cslib.WordRAM.AddressSpace.Bounded.slice`,
  `Cslib.WordRAM.AddressSpace.Bounded.prependBank`,
  `Cslib.WordRAM.AddressSpace.Bounded.appendWords`: preservation of `AddressSpace.Bounded` across
  writes, single-cell pushes, pops, slices, prefix prepends, and suffix appends.
* `Cslib.WordRAM.AddressSpace.prependMem_lt`, `Cslib.WordRAM.AddressSpace.prependMem_add`,
  `Cslib.WordRAM.AddressSpace.update_prependMem_add`,
  `Cslib.WordRAM.AddressSpace.dropBank_prependBank`,
  `Cslib.WordRAM.AddressSpace.prependBank_dropBank`, `Cslib.WordRAM.AddressSpace.appendWords_nil`:
  prefix lookup, shifted update, prepend/drop round-trip identities, and the empty-suffix identity
  for zero-above-frontier address spaces.
* `Cslib.WordRAM.AddressSpace.read?_write?_self`, `Cslib.WordRAM.AddressSpace.read?_write?_ne`,
  `Cslib.WordRAM.AddressSpace.read?_push?_ne`, `Cslib.WordRAM.AddressSpace.read?_push?_self`,
  `Cslib.WordRAM.AddressSpace.pop?_push?`, `Cslib.WordRAM.AddressSpace.read?_slice`:
  read-after-write, read-after-push, push-then-pop cancellation when `mem frontier = 0`, and slice
  read agreement.
* `Cslib.WordRAM.AddressSpace.slice_eq_dropBank`,
  `Cslib.WordRAM.AddressSpace.slice_prependBank_of_le`,
  `Cslib.WordRAM.AddressSpace.slice_prependBank_right`: identities relating `slice` to `dropBank`
  and `prependBank`.
-/

public section

namespace Cslib.WordRAM

/-! ## Address space capabilities -/

/-- Whether a writable address space keeps a constant allocated frontier or may both grow and
shrink. Expansion-only (`growOnly`) resizing is intentionally deferred (see `#13293`). -/
inductive ResizeMode where
  /-- The allocated frontier cannot change. -/
  | fixed
  /-- Cells may be appended at and popped from the allocated frontier. -/
  | full
  deriving DecidableEq, Repr

/-- Access capability of an address space. Pairing `ResizeMode` exclusively with `readWrite` makes a
read-only resizable address space unrepresentable. -/
inductive AddressSpaceMode where
  /-- Cells may be read only; writes and frontier changes are disallowed. -/
  | readOnly
  /-- Cells may be read and written, with frontier changes governed by `resize`. -/
  | readWrite (resize : ResizeMode)
  deriving DecidableEq, Repr

namespace AddressSpaceMode

/-- Whether mode `m` permits writing to existing allocated cells. -/
@[expose] def canWrite : AddressSpaceMode → Bool
  | .readOnly => false
  | .readWrite _ => true

/-- Whether mode `m` permits increasing the allocated frontier. -/
@[expose] def canGrow : AddressSpaceMode → Bool
  | .readWrite .full => true
  | _ => false

/-- Whether mode `m` permits decreasing the allocated frontier. -/
@[expose] def canShrink : AddressSpaceMode → Bool
  | .readWrite .full => true
  | _ => false

/-- Capability `m₁` is at most capability `m₂` when every operation permitted by `m₁` is also
permitted by `m₂`. -/
instance : PartialOrder AddressSpaceMode where
  le m₁ m₂ :=
    (m₁.canWrite = true → m₂.canWrite = true) ∧
    (m₁.canGrow = true → m₂.canGrow = true) ∧
    (m₁.canShrink = true → m₂.canShrink = true)
  le_refl _ := ⟨id, id, id⟩
  le_trans := fun _ _ _ ⟨hw₁, hg₁, hs₁⟩ ⟨hw₂, hg₂, hs₂⟩ => ⟨hw₂ ∘ hw₁, hg₂ ∘ hg₁, hs₂ ∘ hs₁⟩
  le_antisymm m₁ m₂ h₁₂ h₂₁ := by
    rcases m₁ with _ | (_ | _) <;> rcases m₂ with _ | (_ | _) <;>
      simp_all [canWrite, canGrow]

/-- Decidability of the capability order on `AddressSpaceMode`. -/
instance (m₁ m₂ : AddressSpaceMode) : Decidable (m₁ ≤ m₂) :=
  inferInstanceAs (Decidable ((m₁.canWrite = true → m₂.canWrite = true) ∧
    (m₁.canGrow = true → m₂.canGrow = true) ∧
    (m₁.canShrink = true → m₂.canShrink = true)))

/-- Any address space mode permitting growth also permits writing. -/
theorem canWrite_of_canGrow {m : AddressSpaceMode} (h : m.canGrow = true) :
    m.canWrite = true := by
  cases m with
  | readOnly => cases h
  | readWrite _ => rfl

/-- Any address space mode permitting shrinking also permits writing. -/
theorem canWrite_of_canShrink {m : AddressSpaceMode} (h : m.canShrink = true) :
    m.canWrite = true := by
  cases m with
  | readOnly => cases h
  | readWrite _ => rfl

end AddressSpaceMode

/-! ## Word address spaces -/

/-- A zero-indexed, random-access array of unsigned `width`-bit words with `frontier` allocated
cells backed by `mem`. `frontier` is intentionally unrestricted by `width`. -/
@[ext]
structure AddressSpace where
  /-- Cell width in bits. -/
  width : ℕ
  /-- Number of allocated cells, occupying indices `0, …, frontier - 1`. -/
  frontier : ℕ
  /-- Zero-indexed cell backing map. -/
  mem : ℕ → ℕ

namespace AddressSpace

/-- An address space is bounded when every allocated cell holds a `width`-bit word (`Fits t.width`)
and every cell at or above `frontier` is `0`. No upper bound is placed on `frontier`. -/
@[expose] def Bounded (t : AddressSpace) : Prop :=
  (∀ a < t.frontier, Fits t.width (t.mem a)) ∧ (∀ a, t.frontier ≤ a → t.mem a = 0)

/-- Every cell at or above `t.frontier` in a bounded address space holds `0`. -/
theorem Bounded.zero_above {t : AddressSpace} (ht : t.Bounded) {a : ℕ} (ha : t.frontier ≤ a) :
    t.mem a = 0 :=
  ht.2 a ha

/-- Every cell of a bounded address space fits in `t.width` bits, including zeroed cells past
`frontier`. -/
theorem Bounded.mem_fits {t : AddressSpace} (ht : t.Bounded) (a : ℕ) : Fits t.width (t.mem a) := by
  by_cases ha : a < t.frontier
  · exact ht.1 a ha
  · rw [ht.2 a (Nat.not_lt.mp ha)]
    exact fits_zero t.width

/-- Two address spaces that are zero at and above their frontiers are equal if they agree on width,
frontier, and allocated cell values. -/
theorem ext_of_zero_above {t₁ t₂ : AddressSpace}
    (h₁ : ∀ a, t₁.frontier ≤ a → t₁.mem a = 0) (h₂ : ∀ a, t₂.frontier ≤ a → t₂.mem a = 0)
    (hw : t₁.width = t₂.width) (hf : t₁.frontier = t₂.frontier)
    (hmem : ∀ a < t₁.frontier, t₁.mem a = t₂.mem a) : t₁ = t₂ := by
  ext a
  · exact hw
  · exact hf
  · by_cases ha : a < t₁.frontier
    · exact hmem a ha
    · have ha' : t₁.frontier ≤ a := Nat.not_lt.mp ha
      rw [h₁ a ha', h₂ a (hf ▸ ha')]

/-! ### Constructors, views, and operations -/

/-- The empty address space of cell width `width`, with frontier `0` and all backing cells zeroed.
-/
@[expose] def empty (width : ℕ) : AddressSpace :=
  ⟨width, 0, fun _ => 0⟩

/-- Build an address space of cell width `width` containing the elements of `xs`, zero-filled beyond
`xs.length`. -/
@[expose] def ofList (width : ℕ) (xs : List ℕ) : AddressSpace :=
  ⟨width, xs.length, fun a => xs.getD a 0⟩

/-- Read the allocated prefix `0, …, t.frontier - 1` as a list. -/
@[expose] def toList (t : AddressSpace) : List ℕ :=
  readMemSlice t.mem 0 t.frontier

/-- Total allocated storage in bits (`t.frontier * t.width`). -/
@[expose] def bitSpace (t : AddressSpace) : ℕ :=
  t.frontier * t.width

/-- Read cell `a` if `a < t.frontier`, returning `none` out of bounds. -/
@[expose] def read? (t : AddressSpace) (a : ℕ) : Option ℕ :=
  if a < t.frontier then some (t.mem a) else none

/-- Write `v` to cell `a` if `a < t.frontier` and `v` fits in `t.width` bits. -/
@[expose] def write? (t : AddressSpace) (a v : ℕ) : Option AddressSpace :=
  if a < t.frontier ∧ Fits t.width v then
    some ⟨t.width, t.frontier, Function.update t.mem a v⟩
  else
    none

/-- Append a single cell initialized to `v` at `t.frontier` if `v` fits in `t.width` bits. -/
@[expose] def push? (t : AddressSpace) (v : ℕ) : Option AddressSpace :=
  if Fits t.width v then
    some ⟨t.width, t.frontier + 1, Function.update t.mem t.frontier v⟩
  else
    none

/-- Shrink `t.frontier` by `1` when nonempty and clear the released cell to `0`. -/
@[expose] def pop? (t : AddressSpace) : Option AddressSpace :=
  if 1 ≤ t.frontier then
    some ⟨t.width, t.frontier - 1, Function.update t.mem (t.frontier - 1) 0⟩
  else
    none

/-- Extract the contiguous in-frontier slice of `t` starting at `base` of length at most `len`.
When `base + len > t.frontier`, the frontier truncates to `min len (t.frontier - base)` so cells
at or above `t.frontier` are neither materialized as live entries nor read from `t.mem`. Preserves
`t.width` and zero-fills all indices failing `i < len ∧ base + i < t.frontier`. -/
@[expose] def slice (t : AddressSpace) (base len : ℕ) : AddressSpace :=
  ⟨t.width, min len (t.frontier - base),
    fun i => if i < len ∧ base + i < t.frontier then t.mem (base + i) else 0⟩

/-- Prepend `r` prefix cells below `mem`, shifting `mem` indices upward by `r`. -/
@[expose] def prependMem {r : ℕ} (pre : Fin r → ℕ) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : a < r then pre ⟨a, h⟩ else mem (a - r)

/-- Prepend `pre` as an `r`-cell prefix of `b`, enlarging `frontier` by `r` and preserving
`b.width`. -/
@[expose] def prependBank {r : ℕ} (pre : Fin r → ℕ) (b : AddressSpace) : AddressSpace :=
  ⟨b.width, b.frontier + r, prependMem pre b.mem⟩

/-- Drop an `r`-cell prefix from `b`, shifting cells at `a + r` back to `a` and preserving
`b.width`. -/
@[expose] def dropBank (r : ℕ) (b : AddressSpace) : AddressSpace :=
  ⟨b.width, b.frontier - r, fun a => b.mem (a + r)⟩

/-- Append `xs` immediately after `b.frontier`, preserving `b.width`, setting `frontier` to
`b.frontier + xs.length`, reading `b.mem` directly below `b.frontier`, and zero-filling at and above
`b.frontier + xs.length`. -/
@[expose] def appendWords (b : AddressSpace) (xs : List ℕ) : AddressSpace :=
  ⟨b.width, b.frontier + xs.length,
    fun a => if a < b.frontier then b.mem a else xs.getD (a - b.frontier) 0⟩

/-! ### Interface characterizations -/

/-- The empty address space of any width is bounded. -/
@[simp]
theorem bounded_empty (width : ℕ) : (empty width).Bounded :=
  ⟨(fun _ h => nomatch h), fun _ _ => rfl⟩

/-- `ofList width xs` is bounded iff every element of `xs` fits in `width` bits. -/
@[simp]
theorem bounded_ofList_iff {width : ℕ} {xs : List ℕ} :
    (ofList width xs).Bounded ↔ ∀ v ∈ xs, Fits width v := by
  constructor
  · intro h v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    simpa [ofList, List.getElem?_eq_getElem hi] using h.1 i hi
  · refine fun h => ⟨fun a ha => ?_, fun a ha => ?_⟩
    · dsimp only [ofList] at ha ⊢
      simpa [List.getElem?_eq_getElem ha] using h xs[a] (List.getElem_mem ha)
    · dsimp only [ofList] at ha ⊢
      simp [List.getElem?_eq_none ha]

/-- The list projection has length `t.frontier`. -/
@[simp]
theorem length_toList (t : AddressSpace) : t.toList.length = t.frontier :=
  length_readMemSlice t.mem 0 t.frontier

/-- Indexing into `t.toList` returns the corresponding cell of `t.mem`. -/
@[simp]
theorem getElem_toList (t : AddressSpace) (i : ℕ) (hi : i < t.toList.length) :
    t.toList[i] = t.mem i :=
  (getElem_readMemSlice t.mem 0 t.frontier i hi).trans (congrArg t.mem (Nat.zero_add i))

/-- Converting a list to an address space and back yields the original list. -/
@[simp]
theorem toList_ofList (width : ℕ) (xs : List ℕ) : (ofList width xs).toList = xs := by
  apply List.ext_getElem
  · simp [ofList]
  · intro i _ hi
    simp [ofList, hi]

/-- Rebuilding an address space that is zero at and above its frontier from its list projection
recovers the exact address space. -/
theorem ofList_toList {t : AddressSpace} (hz : ∀ a, t.frontier ≤ a → t.mem a = 0) :
    ofList t.width t.toList = t := by
  refine ext_of_zero_above (fun a ha => ?_) hz rfl (length_toList t) (fun a ha => ?_)
  · dsimp only [ofList] at ha ⊢
    simp [List.getElem?_eq_none ha]
  · dsimp only [ofList] at ha ⊢
    simp [List.getElem?_eq_getElem ha]

/-- `read?` succeeds iff `a` is below `t.frontier`, returning `t.mem a`. -/
theorem read?_eq_some {t : AddressSpace} {a v : ℕ} :
    t.read? a = some v ↔ a < t.frontier ∧ t.mem a = v := by
  simp [read?]

/-- `write?` succeeds iff `a < t.frontier` and `v` fits in `t.width` bits. -/
theorem write?_eq_some {t t' : AddressSpace} {a v : ℕ} :
    t.write? a v = some t' ↔
      a < t.frontier ∧ Fits t.width v ∧ ⟨t.width, t.frontier, Function.update t.mem a v⟩ = t' := by
  simp [write?, and_assoc]

/-- `push?` succeeds iff `v` fits in `t.width` bits. -/
theorem push?_eq_some {t t' : AddressSpace} {v : ℕ} :
    t.push? v = some t' ↔
      Fits t.width v ∧ ⟨t.width, t.frontier + 1, Function.update t.mem t.frontier v⟩ = t' := by
  simp [push?]

/-- `pop?` succeeds iff `t` has at least one allocated cell. -/
theorem pop?_eq_some {t t' : AddressSpace} :
    t.pop? = some t' ↔
      1 ≤ t.frontier ∧
        ⟨t.width, t.frontier - 1, Function.update t.mem (t.frontier - 1) 0⟩ = t' := by
  simp [pop?]

/-! ### Invariant preservation and read laws -/

/-- Any value returned by `read?` on a bounded address space fits in `t.width` bits. -/
theorem Bounded.read?_fits {t : AddressSpace} (ht : t.Bounded) {a v : ℕ} (h : t.read? a = some v) :
    Fits t.width v := by
  obtain ⟨ha, rfl⟩ := read?_eq_some.mp h
  exact ht.1 a ha

/-- A successful `write?` preserves `AddressSpace.Bounded`. -/
theorem Bounded.write? {t t' : AddressSpace} (ht : t.Bounded) {a v : ℕ}
    (h : t.write? a v = some t') :
    t'.Bounded := by
  obtain ⟨ha, hv, rfl⟩ := write?_eq_some.mp h
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · rcases eq_or_ne b a with rfl | hba
    · simpa using hv
    · simpa [Function.update_of_ne hba] using ht.1 b hb
  · have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha hb)
    simp [Function.update_of_ne hba, ht.2 b hb]

/-- A successful `push?` preserves `AddressSpace.Bounded`. -/
theorem Bounded.push? {t t' : AddressSpace} (ht : t.Bounded) {v : ℕ} (h : t.push? v = some t') :
    t'.Bounded := by
  obtain ⟨hv, rfl⟩ := push?_eq_some.mp h
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · dsimp only at hb ⊢
    rcases eq_or_ne b t.frontier with rfl | hbf
    · simpa using hv
    · simpa [Function.update_of_ne hbf] using ht.1 b (by omega)
  · dsimp only at hb ⊢
    have hbf : b ≠ t.frontier := by omega
    simp [Function.update_of_ne hbf, ht.2 b (by omega)]

/-- A successful `pop?` preserves `AddressSpace.Bounded`. -/
theorem Bounded.pop? {t t' : AddressSpace} (ht : t.Bounded) (h : t.pop? = some t') :
    t'.Bounded := by
  obtain ⟨hf, rfl⟩ := pop?_eq_some.mp h
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · dsimp only at hb ⊢
    have hbf : b ≠ t.frontier - 1 := by omega
    simpa [Function.update_of_ne hbf] using ht.1 b (by omega)
  · dsimp only at hb ⊢
    rcases eq_or_ne b (t.frontier - 1) with rfl | hbf
    · simp
    · simp [Function.update_of_ne hbf, ht.2 b (by omega)]

/-- Extracting any contiguous `slice` from a bounded address space yields a bounded address space,
truncating to `min len (t.frontier - base)` when `base + len > t.frontier`. -/
theorem Bounded.slice {t : AddressSpace} (ht : t.Bounded) (base len : ℕ) :
    (t.slice base len).Bounded := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only [AddressSpace.slice] at hi ⊢
    have hlt : i < len ∧ base + i < t.frontier := by omega
    simpa [hlt] using ht.1 (base + i) hlt.2
  · dsimp only [AddressSpace.slice] at hi ⊢
    simp [show ¬ (i < len ∧ base + i < t.frontier) by omega]

/-- Reading a prefix cell in `prependMem` returns the corresponding entry of `pre`. -/
@[simp] theorem prependMem_lt {r : ℕ} (pre : Fin r → ℕ) (mem : ℕ → ℕ) (j : Fin r) :
    prependMem pre mem j.val = pre j := by
  simp [prependMem, j.isLt]

/-- Reading at `a + r` in `prependMem` accesses cell `a` of the shifted backing memory. -/
@[simp] theorem prependMem_add {r : ℕ} (pre : Fin r → ℕ) (mem : ℕ → ℕ) (a : ℕ) :
    prependMem pre mem (a + r) = mem a := by
  simp [prependMem]

/-- Updating `prependMem` at `a + r` updates cell `a` of the shifted backing memory. -/
theorem update_prependMem_add {r : ℕ} (pre : Fin r → ℕ) (mem : ℕ → ℕ) (a v : ℕ) :
    Function.update (prependMem pre mem) (a + r) v =
      prependMem pre (Function.update mem a v) := by
  funext b
  by_cases hb : b = a + r
  · subst hb
    simp [prependMem_add]
  · rw [Function.update_of_ne hb]
    unfold prependMem
    split_ifs with h
    · rfl
    · rw [Function.update_of_ne (by omega)]

/-- Dropping the `r`-cell prefix inverts `prependBank`. -/
@[simp] theorem dropBank_prependBank {r : ℕ} (pre : Fin r → ℕ) (b : AddressSpace) :
    dropBank r (prependBank pre b) = b := by
  ext a <;> simp [dropBank, prependBank]

/-- Prepending the first `r` cells of `b` to `dropBank r b` recovers `b` when `r ≤ b.frontier`. -/
theorem prependBank_dropBank {r : ℕ} {b : AddressSpace} (hfr : r ≤ b.frontier) :
    prependBank (fun j : Fin r => b.mem j.val) (dropBank r b) = b := by
  refine AddressSpace.ext rfl (Nat.sub_add_cancel hfr) (funext fun a => ?_)
  dsimp only [prependBank, prependMem, dropBank]
  split_ifs with ha
  · rfl
  · exact congrArg b.mem (Nat.sub_add_cancel (Nat.le_of_not_lt ha))

/-- `prependBank` preserves `AddressSpace.Bounded` when every prefix word fits in `b.width` bits. -/
theorem Bounded.prependBank {r : ℕ} {pre : Fin r → ℕ} {b : AddressSpace}
    (hb : b.Bounded) (hpre : ∀ j, Fits b.width (pre j)) :
    (prependBank pre b).Bounded := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · dsimp only [AddressSpace.prependBank, prependMem] at ha ⊢
    split_ifs with h
    · exact hpre ⟨a, h⟩
    · exact hb.1 (a - r) (by omega)
  · dsimp only [AddressSpace.prependBank, prependMem] at ha ⊢
    rw [dite_eq_right_iff.mpr (fun ha' => absurd ha' (by omega))]
    exact hb.2 (a - r) (by omega)

/-- Appending the empty list leaves an address space that is zero at and above its frontier
unchanged. -/
theorem appendWords_nil {b : AddressSpace} (hzero : ∀ a, b.frontier ≤ a → b.mem a = 0) :
    appendWords b [] = b :=
  ext_of_zero_above
    (fun _ ha => by simp [appendWords, show ¬_ < b.frontier from Nat.not_lt.mpr ha]) hzero rfl rfl
    (fun _ ha => by simp [appendWords, show _ < b.frontier from ha])

/-- `appendWords` preserves `AddressSpace.Bounded` when every appended word fits in `b.width` bits.
-/
theorem Bounded.appendWords {b : AddressSpace} {xs : List ℕ}
    (hb : b.Bounded) (hxs : ∀ v ∈ xs, Fits b.width v) :
    (appendWords b xs).Bounded := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · dsimp only [AddressSpace.appendWords] at ha ⊢
    split_ifs with hlt
    · exact hb.1 a hlt
    · have hi : a - b.frontier < xs.length := by omega
      simpa [List.getElem?_eq_getElem hi] using hxs xs[a - b.frontier] (List.getElem_mem hi)
  · dsimp only [AddressSpace.appendWords] at ha ⊢
    simp [show ¬a < b.frontier by omega, List.getElem?_eq_none (show xs.length ≤ a - b.frontier
      by omega)]

/-- Reading back the cell just written by a successful `write?` yields the written value. -/
theorem read?_write?_self {t t' : AddressSpace} {a v : ℕ} (h : t.write? a v = some t') :
    t'.read? a = some v := by
  obtain ⟨ha, -, rfl⟩ := write?_eq_some.mp h
  simp [read?, ha]

/-- A successful `write?` at `a` leaves `read?` unchanged at every address `b ≠ a`. -/
theorem read?_write?_ne {t t' : AddressSpace} {a b v : ℕ} (h : t.write? a v = some t')
    (hab : b ≠ a) :
    t'.read? b = t.read? b := by
  obtain ⟨-, -, rfl⟩ := write?_eq_some.mp h
  simp [read?, Function.update_of_ne hab]

/-- A successful `push?` preserves `read?` at every address `a ≠ t.frontier`. -/
theorem read?_push?_ne {t t' : AddressSpace} {a v : ℕ} (h : t.push? v = some t')
    (ha : a ≠ t.frontier) : t'.read? a = t.read? a := by
  obtain ⟨-, rfl⟩ := push?_eq_some.mp h
  have hlt : a < t.frontier + 1 ↔ a < t.frontier := by omega
  simp [read?, hlt, Function.update_of_ne ha]

/-- Reading at the prior frontier after a successful `push? v` yields `some v`. -/
theorem read?_push?_self {t t' : AddressSpace} {v : ℕ} (h : t.push? v = some t') :
    t'.read? t.frontier = some v := by
  obtain ⟨-, rfl⟩ := push?_eq_some.mp h
  simp [read?]

/-- Pushing a fitting word onto an address space whose cell at `t.frontier` is `0` and immediately
popping returns the original address space. -/
theorem pop?_push? {t : AddressSpace} (hz : t.mem t.frontier = 0) {v : ℕ} (hv : Fits t.width v) :
    (t.push? v).bind AddressSpace.pop? = some t := by
  simp only [push?, hv, ↓reduceIte, Option.bind_some, pop?, Nat.le_add_left, Nat.add_sub_cancel,
    Function.update_idem, ← hz, Function.update_eq_self]

/-- Reading an offset `i < len` of `t.slice base len` agrees with `t.read? (base + i)`, including
returning `none` when `t.frontier ≤ base + i`. -/
theorem read?_slice {t : AddressSpace} {base len i : ℕ} (hi : i < len) :
    (t.slice base len).read? i = t.read? (base + i) := by
  by_cases h : base + i < t.frontier <;> simp [read?, slice, hi, h] <;> omega

/-- Slicing the suffix of `b` starting at `r` of length `b.frontier - r` agrees with `dropBank r b`
when `b` is zero at and above its frontier (both are empty when `b.frontier ≤ r`). -/
theorem slice_eq_dropBank (r : ℕ) {b : AddressSpace}
    (hzero : ∀ a, b.frontier ≤ a → b.mem a = 0) :
    b.slice r (b.frontier - r) = dropBank r b := by
  refine ext_of_zero_above (fun i hi => ?_) (fun i hi => ?_) rfl (Nat.min_self _) (fun i hi => ?_)
  · dsimp only [slice] at hi ⊢
    exact ite_eq_right (by omega)
  · dsimp only [dropBank] at hi ⊢
    exact hzero (i + r) (by omega)
  · dsimp only [slice, dropBank] at hi ⊢
    rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_comm]

/-- Slicing a range `[base, base + len)` contained in the `r`-cell prefix of `prependBank pre b`
extracts the corresponding entries of `pre`, zero-filled at and above `len`. -/
theorem slice_prependBank_of_le {r base len : ℕ} (pre : Fin r → ℕ) (b : AddressSpace)
    (hle : base + len ≤ r) :
    (prependBank pre b).slice base len =
      ⟨b.width, len, fun i => if h : i < len then pre ⟨base + i, by omega⟩ else 0⟩ := by
  refine AddressSpace.ext rfl ?_ (funext fun i => ?_)
  · dsimp only [slice, prependBank]
    omega
  · by_cases hi : i < len
    · simp [slice, prependBank, prependMem, hi, show base + i < r by omega,
        show base + i < b.frontier + r by omega]
    · simp [slice, hi]

/-- Slicing the shifted suffix `[r, r + b.frontier)` of `prependBank pre b` recovers `b` when `b` is
zero at and above its frontier. -/
theorem slice_prependBank_right {r : ℕ} (pre : Fin r → ℕ) {b : AddressSpace}
    (hzero : ∀ a, b.frontier ≤ a → b.mem a = 0) :
    (prependBank pre b).slice r b.frontier = b := by
  have hz : ∀ a, (prependBank pre b).frontier ≤ a → (prependBank pre b).mem a = 0 := by
    intro a ha
    dsimp only [prependBank, prependMem] at ha ⊢
    rw [dite_eq_right (by omega)]
    exact hzero (a - r) (by omega)
  have hf : (prependBank pre b).frontier - r = b.frontier := Nat.add_sub_cancel _ _
  simpa only [hf] using (slice_eq_dropBank r hz).trans (dropBank_prependBank pre b)

end AddressSpace

/-! ## Indexed address space signatures and stores -/

/-- Assignment of an access mode to each address space index in `ι`. -/
abbrev AddressSpaceSig (ι : Type*) := ι → AddressSpaceMode

/-- Indexed family of independent word address spaces. -/
abbrev AddressSpaceStore (ι : Type*) := ι → AddressSpace

/-- Every address space in the store satisfies `AddressSpace.Bounded`. -/
@[expose] def AddressSpaceStore.Bounded {ι : Type*} (s : AddressSpaceStore ι) : Prop :=
  ∀ i, (s i).Bounded

end Cslib.WordRAM

end

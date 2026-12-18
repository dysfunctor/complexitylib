/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Picture.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.SetNotation
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Picture Operations and Closure Properties of `LOC` and `REC`

This module equips `Cslib.Picture` (defined over `Σ^{**} = Σ^{++} ∪ {Λ}` in
`CslibFrontier.Computability.Languages.Picture.Basic`) with standard rectangular picture
operations—dihedral symmetries (`transpose`, `reverseRows`, `reverseCols`, `rotate90`), horizontal
and vertical concatenation (`colConcat`, `rowConcat`), and positive closures (`colPlus`,
`rowPlus`)—and establishes the classical closure properties of local (`LOC`) and recognizable
(`REC`) picture languages [Giammarresi and Restivo][GiammarresiRestivo1997]:

* `LOC` (`Picture.IsLocalLanguage`) is closed under intersection, all dihedral symmetries, and
  arbitrary adjustment of the empty picture `Picture.empty α`.
* `REC` (`Picture.IsRecognizable`) is closed under alphabetic projections (proved in `Basic`),
  binary and finite unions, intersections, singletons and all finite languages, all dihedral
  symmetries, horizontal and vertical concatenation, and horizontal and vertical positive closure.
* Both `Set.univ` and `nonemptyUniv α` (`α⁺⁺`) belong to `REC` if and only if `α` is finite.

Vertical operations (`rowConcatLang`, `rowPlus`) and horizontal reflection (`reverseCols`) are
derived from their horizontal counterparts by transposition duality.

## Main definitions

* `Cslib.Picture.single`, `Cslib.Picture.const`: `1 × 1` and constant `m × n` pictures.
* `Cslib.Picture.transpose`, `Cslib.Picture.reverseRows`, `Cslib.Picture.reverseCols`,
  `Cslib.Picture.rotate90`: dihedral symmetries of pictures.
* `Cslib.Picture.colConcat`, `Cslib.Picture.rowConcat`, `Cslib.Picture.sliceCols`: horizontal (`⊘`)
  and vertical (`⊖`) concatenation of pictures with matching row or column counts, and horizontal
  column slicing.
* `Cslib.Picture.nonemptyUniv`, `Cslib.Picture.complInNonempty`: the nonempty universe `α⁺⁺` and
  complementation relative to `α⁺⁺`.
* `Cslib.Picture.colConcatLang`, `Cslib.Picture.rowConcatLang`, `Cslib.Picture.ColPlus`,
  `Cslib.Picture.RowPlus`, `Cslib.Picture.colPlus`, `Cslib.Picture.rowPlus`: language-level
  concatenations and positive closures.

## Main results

* `Cslib.Picture.IsLocalLanguage.inter`, `IsLocalLanguage.transpose`,
  `IsLocalLanguage.reverseRows`, `IsLocalLanguage.reverseCols`, `IsLocalLanguage.rotate90`:
  closure of `LOC` under intersection and dihedral symmetries.
* `Cslib.Picture.isRecognizable_nonemptyUniv_iff`, `Cslib.Picture.isRecognizable_univ_iff`:
  `α⁺⁺` and `α**` are recognizable iff `α` is finite.
* `Cslib.Picture.IsRecognizable.union`, `IsRecognizable.inter`, `IsRecognizable.iUnion`,
  `IsRecognizable.singleton`, `IsRecognizable.of_finite`: boolean and finite-language closure of
  `REC`.
* `Cslib.Picture.IsRecognizable.transpose`, `IsRecognizable.reverseRows`,
  `IsRecognizable.reverseCols`, `IsRecognizable.rotate90`: dihedral symmetry closures of `REC`.
* `Cslib.Picture.IsRecognizable.colConcat`, `IsRecognizable.rowConcat`,
  `IsRecognizable.colPlus`, `IsRecognizable.rowPlus`: horizontal and vertical concatenation and
  positive closure of `REC`.

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997]
-/

public section

universe u v w

namespace Cslib.Picture

variable {α : Type u} {Γ : Type v} {Δ : Type w}

/-! ### Picture constructors, symmetries, and concatenation -/

/-- Two pictures with equal dimensions and equal entries at every natural-number coordinate are
equal. -/
theorem ext_nat {p q : Picture α} (hrows : p.rows = q.rows) (hcols : p.cols = q.cols)
    (hentry : ∀ (r c : ℕ) (hr : r < p.rows) (hc : c < p.cols),
      p.entry ⟨r, hr⟩ ⟨c, hc⟩ = q.entry ⟨r, hrows ▸ hr⟩ ⟨c, hcols ▸ hc⟩) : p = q :=
  Picture.ext hrows hcols fun r c => hentry r.val c.val r.isLt c.isLt

/-- Equal pictures have equal entries at corresponding coordinates. -/
theorem entry_eq_of_eq {p q : Picture α} (h : p = q) (r : Fin p.rows) (c : Fin p.cols) :
    p.entry r c = q.entry (Fin.cast (congrArg rows h) r) (Fin.cast (congrArg cols h) c) := by
  subst h; rfl

/-- Equal pictures have equal bordered entries at corresponding coordinates. -/
theorem bordered_eq_of_eq {p q : Picture α} (h : p = q)
    (r : Fin (p.rows + 2)) (c : Fin (p.cols + 2)) :
    p.bordered r c = q.bordered (r.cast (by rw [h])) (c.cast (by rw [h])) := by
  subst h; rfl

/-- Equal pictures have equal `2 × 2` windows at corresponding coordinates. -/
theorem window_eq_of_eq {p q : Picture α} (h : p = q)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) :
    p.window r c = q.window (r.cast (by rw [h])) (c.cast (by rw [h])) := by
  subst h; rfl

/-- A `1 × 1` picture containing a single symbol `a`. -/
@[expose] def single (a : α) : Picture α where
  rows := 1
  cols := 1
  empty_iff := by decide
  entry _ _ := a

/-- A constant `m × n` picture filled with `a`, for valid picture dimensions `m = 0 ↔ n = 0`. -/
@[expose] def const (m n : ℕ) (hdim : m = 0 ↔ n = 0) (a : α) : Picture α where
  rows := m
  cols := n
  empty_iff := hdim
  entry _ _ := a

/-- Transpose a picture, swapping rows and columns. -/
@[expose] def transpose (p : Picture α) : Picture α where
  rows := p.cols
  cols := p.rows
  empty_iff := p.empty_iff.symm
  entry r c := p.entry c r

/-- Reflect a picture vertically (reversing the order of rows). -/
@[expose] def reverseRows (p : Picture α) : Picture α where
  rows := p.rows
  cols := p.cols
  empty_iff := p.empty_iff
  entry r c := p.entry r.rev c

/-- Reflect a picture horizontally (reversing the order of columns). -/
@[expose] def reverseCols (p : Picture α) : Picture α where
  rows := p.rows
  cols := p.cols
  empty_iff := p.empty_iff
  entry r c := p.entry r c.rev

/-- Rotate a picture 90 degrees clockwise: bottom-left moves to top-left. -/
@[expose] def rotate90 (p : Picture α) : Picture α :=
  p.reverseRows.transpose

/-- Horizontal (column) concatenation `p ⊘ q` of two pictures with the same number of rows.
Because `p.rows = q.rows` is required, `Picture.empty α` (`0 × 0`) concatenates only with
`Picture.empty α` (yielding `Picture.empty α`), not with nonempty pictures. -/
@[expose] def colConcat (p q : Picture α) (h : p.rows = q.rows) : Picture α where
  rows := p.rows
  cols := p.cols + q.cols
  empty_iff := by grind
  entry r c :=
    if hc : c.val < p.cols then
      p.entry r ⟨c.val, hc⟩
    else
      q.entry (r.cast h) ⟨c.val - p.cols, by omega⟩

/-- Vertical (row) concatenation `p ⊖ q` of two pictures with the same number of columns.
Because `p.cols = q.cols` is required, `Picture.empty α` (`0 × 0`) concatenates only with
`Picture.empty α` (yielding `Picture.empty α`), not with nonempty pictures. -/
@[expose] def rowConcat (p q : Picture α) (h : p.cols = q.cols) : Picture α where
  rows := p.rows + q.rows
  cols := p.cols
  empty_iff := by grind
  entry r c :=
    if hr : r.val < p.rows then
      p.entry ⟨r.val, hr⟩ c
    else
      q.entry ⟨r.val - p.rows, by omega⟩ (c.cast h)

@[simp, scoped grind =] theorem single_rows (a : α) : (single a).rows = 1 := rfl
@[simp, scoped grind =] theorem single_cols (a : α) : (single a).cols = 1 := rfl
@[simp, scoped grind =] theorem single_entry (a : α) (r : Fin 1) (c : Fin 1) :
    (single a).entry r c = a := rfl
@[simp] theorem isNonempty_single (a : α) : (single a).IsNonempty :=
  ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

@[simp, scoped grind =] theorem const_rows (m n : ℕ) (hdim : m = 0 ↔ n = 0) (a : α) :
    (const m n hdim a).rows = m := rfl
@[simp, scoped grind =] theorem const_cols (m n : ℕ) (hdim : m = 0 ↔ n = 0) (a : α) :
    (const m n hdim a).cols = n := rfl
@[simp, scoped grind =] theorem const_entry (m n : ℕ) (hdim : m = 0 ↔ n = 0) (a : α)
    (r : Fin m) (c : Fin n) : (const m n hdim a).entry r c = a := rfl
@[simp, scoped grind =] theorem isNonempty_const {m n : ℕ} (hdim : m = 0 ↔ n = 0) (a : α) :
    (const m n hdim a).IsNonempty ↔ 0 < m ∧ 0 < n := Iff.rfl

@[simp, scoped grind =] theorem transpose_rows (p : Picture α) : p.transpose.rows = p.cols := rfl
@[simp, scoped grind =] theorem transpose_cols (p : Picture α) : p.transpose.cols = p.rows := rfl
@[simp, scoped grind =] theorem transpose_entry (p : Picture α) (r : Fin p.cols) (c : Fin p.rows) :
    p.transpose.entry r c = p.entry c r := rfl
@[simp, scoped grind =] theorem transpose_transpose (p : Picture α) : p.transpose.transpose = p :=
  rfl
@[simp, scoped grind =] theorem transpose_empty : (empty α).transpose = empty α :=
  Picture.ext rfl rfl fun r => Fin.elim0 r
@[simp, scoped grind =] theorem isNonempty_transpose (p : Picture α) :
    p.transpose.IsNonempty ↔ p.IsNonempty := and_comm
@[simp, scoped grind =] theorem map_transpose (f : α → Γ) (p : Picture α) :
    (p.map f).transpose = p.transpose.map f := rfl

@[simp, scoped grind =] theorem reverseRows_rows (p : Picture α) : p.reverseRows.rows = p.rows :=
  rfl
@[simp, scoped grind =] theorem reverseRows_cols (p : Picture α) : p.reverseRows.cols = p.cols :=
  rfl
@[simp, scoped grind =] theorem reverseRows_entry (p : Picture α) (r : Fin p.rows)
    (c : Fin p.cols) : p.reverseRows.entry r c = p.entry r.rev c := rfl
@[simp, scoped grind =] theorem reverseRows_reverseRows (p : Picture α) :
    p.reverseRows.reverseRows = p :=
  Picture.ext rfl rfl fun r c => by
    change p.entry r.rev.rev c = p.entry r c
    rw [Fin.rev_rev]
@[simp, scoped grind =] theorem reverseRows_empty : (empty α).reverseRows = empty α :=
  Picture.ext rfl rfl fun r => Fin.elim0 r
@[simp, scoped grind =] theorem isNonempty_reverseRows (p : Picture α) :
    p.reverseRows.IsNonempty ↔ p.IsNonempty := Iff.rfl
@[simp, scoped grind =] theorem map_reverseRows (f : α → Γ) (p : Picture α) :
    (p.map f).reverseRows = p.reverseRows.map f := rfl

@[simp, scoped grind =] theorem reverseCols_rows (p : Picture α) : p.reverseCols.rows = p.rows :=
  rfl
@[simp, scoped grind =] theorem reverseCols_cols (p : Picture α) : p.reverseCols.cols = p.cols :=
  rfl
@[simp, scoped grind =] theorem reverseCols_entry (p : Picture α) (r : Fin p.rows)
    (c : Fin p.cols) : p.reverseCols.entry r c = p.entry r c.rev := rfl
@[simp, scoped grind =] theorem reverseCols_reverseCols (p : Picture α) :
    p.reverseCols.reverseCols = p :=
  Picture.ext rfl rfl fun r c => by
    change p.entry r c.rev.rev = p.entry r c
    rw [Fin.rev_rev]
@[simp, scoped grind =] theorem isNonempty_reverseCols (p : Picture α) :
    p.reverseCols.IsNonempty ↔ p.IsNonempty := Iff.rfl
@[simp, scoped grind =] theorem map_reverseCols (f : α → Γ) (p : Picture α) :
    (p.map f).reverseCols = p.reverseCols.map f := rfl

@[simp, scoped grind =] theorem rotate90_rows (p : Picture α) : p.rotate90.rows = p.cols := rfl
@[simp, scoped grind =] theorem rotate90_cols (p : Picture α) : p.rotate90.cols = p.rows := rfl
@[simp, scoped grind =] theorem isNonempty_rotate90 (p : Picture α) :
    p.rotate90.IsNonempty ↔ p.IsNonempty := and_comm
@[simp, scoped grind =] theorem map_rotate90 (f : α → Γ) (p : Picture α) :
    (p.map f).rotate90 = p.rotate90.map f := rfl

/-- Four clockwise quarter turns return the original picture. -/
theorem rotate90_four (p : Picture α) : p.rotate90.rotate90.rotate90.rotate90 = p :=
  Picture.ext rfl rfl fun r c => by
    change p.entry r.rev.rev c.rev.rev = p.entry r c
    rw [Fin.rev_rev, Fin.rev_rev]

@[simp, scoped grind =] theorem colConcat_rows (p q : Picture α) (h : p.rows = q.rows) :
    (p.colConcat q h).rows = p.rows := rfl
@[simp, scoped grind =] theorem colConcat_cols (p q : Picture α) (h : p.rows = q.rows) :
    (p.colConcat q h).cols = p.cols + q.cols := rfl
@[simp, scoped grind =] theorem rowConcat_rows (p q : Picture α) (h : p.cols = q.cols) :
    (p.rowConcat q h).rows = p.rows + q.rows := rfl
@[simp, scoped grind =] theorem rowConcat_cols (p q : Picture α) (h : p.cols = q.cols) :
    (p.rowConcat q h).cols = p.cols := rfl

/-- Entry of `p.colConcat q h` in the left half (`c < p.cols`). -/
@[scoped grind =] theorem colConcat_entry_left (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.colConcat q h).rows) (c : Fin (p.colConcat q h).cols) (hc : c.val < p.cols) :
    (p.colConcat q h).entry r c = p.entry r ⟨c.val, hc⟩ := by
  simp [colConcat, hc]

/-- Entry of `p.colConcat q h` in the right half (`p.cols ≤ c`). -/
@[scoped grind =] theorem colConcat_entry_right (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.colConcat q h).rows) (c : Fin (p.colConcat q h).cols) (hc : p.cols ≤ c.val) :
    (p.colConcat q h).entry r c = q.entry (r.cast h) ⟨c.val - p.cols, by grind⟩ := by
  simp [colConcat, Nat.not_lt.2 hc]

/-- Entry of `p.rowConcat q h` in the top half (`r < p.rows`). -/
@[scoped grind =] theorem rowConcat_entry_top (p q : Picture α) (h : p.cols = q.cols)
    (r : Fin (p.rowConcat q h).rows) (c : Fin (p.rowConcat q h).cols) (hr : r.val < p.rows) :
    (p.rowConcat q h).entry r c = p.entry ⟨r.val, hr⟩ c := by
  simp [rowConcat, hr]

/-- Entry of `p.rowConcat q h` in the bottom half (`p.rows ≤ r`). -/
@[scoped grind =] theorem rowConcat_entry_bottom (p q : Picture α) (h : p.cols = q.cols)
    (r : Fin (p.rowConcat q h).rows) (c : Fin (p.rowConcat q h).cols) (hr : p.rows ≤ r.val) :
    (p.rowConcat q h).entry r c = q.entry ⟨r.val - p.rows, by grind⟩ (c.cast h) := by
  simp [rowConcat, Nat.not_lt.2 hr]

theorem colConcat_congr {p₁ p₂ q₁ q₂ : Picture α} {h₁ : p₁.rows = q₁.rows}
    {h₂ : p₂.rows = q₂.rows} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    p₁.colConcat q₁ h₁ = p₂.colConcat q₂ h₂ := by
  subst hp; subst hq; rfl

theorem rowConcat_congr {p₁ p₂ q₁ q₂ : Picture α} {h₁ : p₁.cols = q₁.cols}
    {h₂ : p₂.cols = q₂.cols} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    p₁.rowConcat q₁ h₁ = p₂.rowConcat q₂ h₂ := by
  subst hp; subst hq; rfl

theorem map_colConcat (f : α → Γ) (p q : Picture α) (h : p.rows = q.rows) :
    (p.colConcat q h).map f = (p.map f).colConcat (q.map f) h := by
  refine ext_nat rfl rfl fun r c hr hc => ?_
  by_cases hlt : c < p.cols <;> grind [Fin.val_cast]

theorem map_rowConcat (f : α → Γ) (p q : Picture α) (h : p.cols = q.cols) :
    (p.rowConcat q h).map f = (p.map f).rowConcat (q.map f) h := by
  refine ext_nat rfl rfl fun r c hr hc => ?_
  by_cases hlt : r < p.rows <;> grind [Fin.val_cast]

@[simp, scoped grind =] theorem isNonempty_colConcat_iff {p q : Picture α} (h : p.rows = q.rows) :
    (p.colConcat q h).IsNonempty ↔ p.IsNonempty := by
  grind

@[simp, scoped grind =] theorem isNonempty_rowConcat_iff {p q : Picture α} (h : p.cols = q.cols) :
    (p.rowConcat q h).IsNonempty ↔ p.IsNonempty := by
  grind

theorem colConcat_transpose (p q : Picture α) (h : p.rows = q.rows) :
    (p.colConcat q h).transpose = p.transpose.rowConcat q.transpose h := by
  refine ext_nat rfl rfl fun r c hr hc => ?_
  by_cases hlt : r < p.cols <;> grind [Fin.val_cast]

theorem rowConcat_transpose (p q : Picture α) (h : p.cols = q.cols) :
    (p.rowConcat q h).transpose = p.transpose.colConcat q.transpose h := by
  refine ext_nat rfl rfl fun r c hr hc => ?_
  by_cases hlt : c < p.rows <;> grind [Fin.val_cast]

/-- Equal column concatenations of equal-width left halves have equal left and right halves. -/
theorem colConcat_inj_of_cols_eq {p₁ q₁ p₂ q₂ : Picture α}
    (h₁ : p₁.rows = q₁.rows) (h₂ : p₂.rows = q₂.rows)
    (hc : p₁.cols = p₂.cols) (heq : p₁.colConcat q₁ h₁ = p₂.colConcat q₂ h₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hr : p₁.rows = p₂.rows := by simpa only [colConcat_rows] using congrArg Picture.rows heq
  have hqc : q₁.cols = q₂.cols := by
    have := congrArg Picture.cols heq; simp only [colConcat_cols] at this; omega
  constructor
  · refine ext_nat hr hc fun r c hr' hc' => ?_
    have h := entry_eq_of_eq heq ⟨r, hr'⟩ ⟨c, by simp only [colConcat_cols]; omega⟩
    grind [Fin.val_cast]
  · refine ext_nat (by grind) hqc fun r c hr' hc' => ?_
    have h := entry_eq_of_eq heq ⟨r, by grind⟩ ⟨p₁.cols + c, by simp only [colConcat_cols]; omega⟩
    rw [colConcat_entry_right _ _ _ _ _ (Nat.le_add_right _ _),
      colConcat_entry_right _ _ _ _ _ (by simp only [Fin.val_cast]; omega)] at h
    convert h using 1 <;>
      exact congrArg₂ _ (Fin.ext rfl) (Fin.ext (by simp [Fin.cast, hc]))

/-! ### Tile symmetries and bordered-window lemmas -/

namespace Tile

/-- Transpose a `2 × 2` tile across its main diagonal. -/
@[expose] def transpose (t : Tile Γ) : Tile Γ where
  topLeft := t.topLeft
  topRight := t.bottomLeft
  bottomLeft := t.topRight
  bottomRight := t.bottomRight

/-- Reflect a `2 × 2` tile vertically (swapping top and bottom rows). -/
@[expose] def reverseRows (t : Tile Γ) : Tile Γ where
  topLeft := t.bottomLeft
  topRight := t.bottomRight
  bottomLeft := t.topLeft
  bottomRight := t.topRight

/-- Top-left entry of `t.transpose`. -/
@[simp] theorem transpose_topLeft (t : Tile Γ) :
    t.transpose.topLeft = t.topLeft := rfl
/-- Top-right entry of `t.transpose`. -/
@[simp] theorem transpose_topRight (t : Tile Γ) :
    t.transpose.topRight = t.bottomLeft := rfl
/-- Bottom-left entry of `t.transpose`. -/
@[simp] theorem transpose_bottomLeft (t : Tile Γ) :
    t.transpose.bottomLeft = t.topRight := rfl
/-- Bottom-right entry of `t.transpose`. -/
@[simp] theorem transpose_bottomRight (t : Tile Γ) :
    t.transpose.bottomRight = t.bottomRight := rfl

/-- Top-left entry of `t.reverseRows`. -/
@[simp] theorem reverseRows_topLeft (t : Tile Γ) :
    t.reverseRows.topLeft = t.bottomLeft := rfl
/-- Top-right entry of `t.reverseRows`. -/
@[simp] theorem reverseRows_topRight (t : Tile Γ) :
    t.reverseRows.topRight = t.bottomRight := rfl
/-- Bottom-left entry of `t.reverseRows`. -/
@[simp] theorem reverseRows_bottomLeft (t : Tile Γ) :
    t.reverseRows.bottomLeft = t.topLeft := rfl
/-- Bottom-right entry of `t.reverseRows`. -/
@[simp] theorem reverseRows_bottomRight (t : Tile Γ) :
    t.reverseRows.bottomRight = t.topRight := rfl

@[simp] theorem transpose_transpose (t : Tile Γ) :
    t.transpose.transpose = t := rfl
@[simp] theorem reverseRows_reverseRows (t : Tile Γ) :
    t.reverseRows.reverseRows = t := rfl

end Tile

attribute [scoped grind =] Tile.transpose_transpose Tile.reverseRows_reverseRows

@[simp, scoped grind =] theorem bordered_transpose (p : Picture α)
    (r : Fin (p.cols + 2)) (c : Fin (p.rows + 2)) :
    p.transpose.bordered r c = p.bordered c r := by
  by_cases h : 0 < r.val ∧ r.val ≤ p.cols ∧ 0 < c.val ∧ c.val ≤ p.rows <;> grind

@[scoped grind =] theorem bordered_reverseRows (p : Picture α)
    (r : Fin (p.rows + 2)) (c : Fin (p.cols + 2)) :
    p.reverseRows.bordered r c = p.bordered r.rev c := by
  by_cases h : 0 < r.val ∧ r.val ≤ p.rows ∧ 0 < c.val ∧ c.val ≤ p.cols <;> grind

@[scoped grind =] theorem bordered_colConcat_left (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.rows + 2)) {c : Fin (p.cols + 2)} (hc_le : c.val ≤ p.cols) :
    (p.colConcat q h).bordered r ⟨c.val, by simp only [colConcat_cols]; omega⟩ =
      p.bordered r c := by
  by_cases hmem : 0 < r.val ∧ r.val ≤ p.rows ∧ 0 < c.val <;> grind

@[scoped grind =] theorem bordered_colConcat_right (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.rows + 2)) {c : Fin (q.cols + 2)} (hc_pos : 0 < c.val) :
    (p.colConcat q h).bordered r ⟨p.cols + c.val, by
      have := c.isLt
      simp only [colConcat_cols]
      omega⟩ =
      q.bordered (r.cast (by omega)) c := by
  by_cases hmem : 0 < r.val ∧ r.val ≤ p.rows ∧ c.val ≤ q.cols <;> grind [Fin.val_cast]

@[simp] theorem window_transpose (p : Picture α)
    (r : Fin (p.cols + 1)) (c : Fin (p.rows + 1)) :
    p.transpose.window r c = (p.window c r).transpose := by
  suffices ∀ (r' : Fin (p.transpose.rows + 1)) (c' : Fin (p.transpose.cols + 1)),
      r'.val = r.val → c'.val = c.val → p.transpose.window r' c' = (p.window c r).transpose from
    this r c rfl rfl
  intro r' c' hr hc
  ext1 <;> simp [hr, hc]

theorem window_reverseRows (p : Picture α)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) :
    p.reverseRows.window r c = (p.window r.rev c).reverseRows := by
  have h1 : (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (p.rows + 2)).rev =
      ⟨r.rev.val + 1, Nat.succ_lt_succ r.rev.isLt⟩ :=
    Fin.ext (by
      simp only [Fin.val_rev, Nat.succ_sub_succ_eq_sub]
      exact Nat.sub_add_comm (Nat.le_of_lt_succ r.isLt))
  have h2 : (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ : Fin (p.rows + 2)).rev =
      ⟨r.rev.val, Nat.lt_succ_of_lt r.rev.isLt⟩ :=
    Fin.ext (by simp only [Fin.val_rev, Nat.succ_sub_succ_eq_sub])
  suffices ∀ (r' : Fin (p.reverseRows.rows + 1)) (c' : Fin (p.reverseRows.cols + 1)),
      r'.val = r.val → c'.val = c.val → p.reverseRows.window r' c' = (p.window r.rev c).reverseRows
    from this r c rfl rfl
  intro r' c' hr hc
  ext1 <;> simp [-Fin.val_rev, bordered_reverseRows, h1, h2, hr, hc]

theorem window_colConcat_left (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.rows + 1)) {c : Fin (p.cols + 1)} (hc : c.val < p.cols) :
    (p.colConcat q h).window r ⟨c.val, by simp only [colConcat_cols]; omega⟩ = p.window r c := by
  ext1 <;> grind

theorem window_colConcat_right (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.rows + 1)) {c : Fin (q.cols + 1)} (hc : 0 < c.val) :
    (p.colConcat q h).window r ⟨p.cols + c.val, by
      have := c.isLt; simp only [colConcat_cols]; omega⟩ =
      q.window (r.cast (by omega)) c := by
  ext1 <;> grind [Fin.val_cast]

theorem window_colConcat_seam (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.rows + 1)) :
    (p.colConcat q h).window r ⟨p.cols, by simp only [colConcat_cols]; omega⟩ =
      ⟨(p.window r ⟨p.cols, by omega⟩).topLeft,
       (q.window (r.cast (by omega)) ⟨0, by omega⟩).topRight,
       (p.window r ⟨p.cols, by omega⟩).bottomLeft,
       (q.window (r.cast (by omega)) ⟨0, by omega⟩).bottomRight⟩ := by
  ext1 <;> grind [Fin.val_cast]

/-- Every window with `c < p.cols` has an interior entry in its right column. -/
private theorem window_right_isSome (p : Picture α)
    (r : Fin (p.rows + 1)) {c : Fin (p.cols + 1)} (hc : c.val < p.cols) :
    (p.window r c).topRight.isSome ∨ (p.window r c).bottomRight.isSome := by
  by_cases hr0 : r.val = 0
  · right; grind
  · left; grind

/-- Every window with `0 < c` has an interior entry in its left column. -/
private theorem window_left_isSome (p : Picture α)
    (r : Fin (p.rows + 1)) {c : Fin (p.cols + 1)} (hc : 0 < c.val) :
    (p.window r c).topLeft.isSome ∨ (p.window r c).bottomLeft.isSome := by
  by_cases hr0 : r.val = 0
  · right; grind
  · left; grind

/-! ### Picture language operations -/

/-- The universal language `α⁺⁺` of all nonempty finite pictures over `α`. -/
@[expose] def nonemptyUniv (α : Type u) : Set (Picture α) :=
  {p | p.IsNonempty}

/-- Complement of a picture language relative to the nonempty universe `α⁺⁺`. -/
@[expose] def complInNonempty (L : Set (Picture α)) : Set (Picture α) :=
  {p | p.IsNonempty ∧ p ∉ L}

theorem complInNonempty_complInNonempty_of_subset {L : Set (Picture α)}
    (hL : L ⊆ nonemptyUniv α) : complInNonempty (complInNonempty L) = L := by
  ext p
  simp only [complInNonempty, Set.mem_ofPred_eq, not_and, not_not]
  exact ⟨fun ⟨hp, h⟩ => h hp, fun hp => ⟨hL hp, fun _ => hp⟩⟩

/-- Horizontal (column) concatenation `L₁ ⊘ L₂` of two picture languages. Matching row counts are
required, so `Picture.empty α` (`Λ`) concatenates only with `Picture.empty α` (matching
[GiammarresiRestivo1997] identically on `Σ⁺⁺` rather than treating `Λ` as a neutral element for
nonempty pictures). -/
@[expose] def colConcatLang (L₁ L₂ : Set (Picture α)) : Set (Picture α) :=
  {p | ∃ p₁ ∈ L₁, ∃ p₂ ∈ L₂, ∃ h : p₁.rows = p₂.rows, p = p₁.colConcat p₂ h}

/-- Vertical (row) concatenation `L₁ ⊖ L₂` of two picture languages. Matching column counts are
required, so `Picture.empty α` (`Λ`) concatenates only with `Picture.empty α` (matching
[GiammarresiRestivo1997] identically on `Σ⁺⁺` rather than treating `Λ` as a neutral element for
nonempty pictures). -/
@[expose] def rowConcatLang (L₁ L₂ : Set (Picture α)) : Set (Picture α) :=
  {p | ∃ p₁ ∈ L₁, ∃ p₂ ∈ L₂, ∃ h : p₁.cols = p₂.cols, p = p₁.rowConcat p₂ h}

/-- Positive horizontal (column) closure `L⊘⁺`: column concatenation of one or more pictures
from `L` of equal row count. -/
inductive ColPlus (L : Set (Picture α)) : Picture α → Prop
  /-- A single picture from `L`. -/
  | single {p : Picture α} (hp : p ∈ L) : ColPlus L p
  /-- Prepending a picture from `L` to the left of an element of `ColPlus L` of the same height. -/
  | cons {p q : Picture α} (hp : p ∈ L) (hq : ColPlus L q) (h : p.rows = q.rows) :
      ColPlus L (p.colConcat q h)

/-- Positive vertical (row) closure `L⊖⁺`: row concatenation of one or more pictures from `L`
of equal column count. -/
inductive RowPlus (L : Set (Picture α)) : Picture α → Prop
  /-- A single picture from `L`. -/
  | single {p : Picture α} (hp : p ∈ L) : RowPlus L p
  /-- Prepending a picture from `L` above an element of `RowPlus L` of the same width. -/
  | cons {p q : Picture α} (hp : p ∈ L) (hq : RowPlus L q) (h : p.cols = q.cols) :
      RowPlus L (p.rowConcat q h)

/-- Positive horizontal (column) closure `L⊘⁺` as a set of pictures. -/
@[expose] def colPlus (L : Set (Picture α)) : Set (Picture α) :=
  {p | ColPlus L p}

/-- Positive vertical (row) closure `L⊖⁺` as a set of pictures. -/
@[expose] def rowPlus (L : Set (Picture α)) : Set (Picture α) :=
  {p | RowPlus L p}

/-! ### Closure of `LOC` under empty-picture adjustment, intersection, and symmetries -/

/-- Adjusting membership of the empty picture `Λ` preserves locality: adding or removing
`Tile.allBorder` affects only `Picture.empty α`. -/
theorem IsLocalLanguage.of_eq_on_isNonempty {L₁ L₂ : Set (Picture α)}
    (h₁ : IsLocalLanguage L₁) (hpos : ∀ p : Picture α, p.IsNonempty → (p ∈ L₁ ↔ p ∈ L₂)) :
    IsLocalLanguage L₂ := by
  classical
  obtain ⟨Θ, hΘ⟩ := h₁
  refine ⟨if empty α ∈ L₂ then insert Tile.allBorder Θ else Θ \ {Tile.allBorder},
    Set.ext fun p => ?_⟩
  by_cases hp : p.IsNonempty
  · rw [← hpos p hp, ← hΘ]
    simp only [localLanguage, Set.mem_ofPred_eq, IsLocal]
    refine forall₂_congr fun r c => ?_
    have hne := window_ne_allBorder_of_isNonempty hp r c
    by_cases hE : empty α ∈ L₂ <;> simp [hE, hne]
  · obtain rfl := not_isNonempty_iff_eq_empty.1 hp
    simp only [localLanguage, Set.mem_ofPred_eq, isLocal_empty_iff]
    by_cases hE : empty α ∈ L₂ <;> simp [hE]

theorem isLocalLanguage_empty : IsLocalLanguage (∅ : Set (Picture α)) := by
  refine ⟨∅, Set.ext fun p => ?_⟩
  simp only [localLanguage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  exact h ⟨0, by omega⟩ ⟨0, by omega⟩

theorem isLocalLanguage_univ : IsLocalLanguage (Set.univ : Set (Picture α)) :=
  ⟨Set.univ, by ext p; simp [localLanguage, IsLocal]⟩

theorem isLocalLanguage_nonemptyUniv : IsLocalLanguage (nonemptyUniv α) := by
  refine ⟨{t | t ≠ Tile.allBorder}, Set.ext fun p => ?_⟩
  simp only [localLanguage, nonemptyUniv, Set.mem_ofPred_eq, IsLocal]
  constructor
  · intro h
    by_contra hne
    obtain rfl := not_isNonempty_iff_eq_empty.1 hne
    exact h ⟨0, by omega⟩ ⟨0, by omega⟩ (window_empty _ _)
  · intro hp r c
    exact window_ne_allBorder_of_isNonempty hp r c

/-- Local picture languages are closed under intersection [GiammarresiRestivo1997]. -/
theorem IsLocalLanguage.inter {L₁ L₂ : Set (Picture α)}
    (h₁ : IsLocalLanguage L₁) (h₂ : IsLocalLanguage L₂) :
    IsLocalLanguage (L₁ ∩ L₂) := by
  rcases h₁ with ⟨Θ₁, rfl⟩
  rcases h₂ with ⟨Θ₂, rfl⟩
  refine ⟨Θ₁ ∩ Θ₂, Set.ext fun p => ?_⟩
  simp only [Set.mem_inter_iff, localLanguage, Set.mem_ofPred_eq, IsLocal]
  exact ⟨fun h => ⟨fun r c => (h r c).1, fun r c => (h r c).2⟩,
    fun ⟨h1, h2⟩ r c => ⟨h1 r c, h2 r c⟩⟩

private theorem localLanguage_image_invol
    (f : Picture α → Picture α) (g : Tile α → Tile α)
    (hf_invol : ∀ p, f (f p) = p)
    (hg_invol : ∀ t, g (g t) = t)
    (hwin : ∀ (p : Picture α) (r : Fin ((f p).rows + 1)) (c : Fin ((f p).cols + 1)),
      ∃ (r' : Fin (p.rows + 1)) (c' : Fin (p.cols + 1)), (f p).window r c = g (p.window r' c'))
    (Θ : Set (Tile α)) :
    localLanguage (g '' Θ) = f '' localLanguage Θ := by
  ext p
  constructor
  · intro hpw
    refine ⟨f p, fun r c => ?_, hf_invol p⟩
    obtain ⟨r', c', heq⟩ := hwin p r c
    obtain ⟨t, ht, hgt⟩ := hpw r' c'
    have hwin_eq : (f p).window r c = t := by rw [heq, ← hgt, hg_invol]
    rwa [hwin_eq]
  · rintro ⟨q, hqw, rfl⟩ r c
    obtain ⟨r', c', heq⟩ := hwin q r c
    exact ⟨q.window r' c', hqw r' c', heq.symm⟩

/-- Local picture languages are closed under transposition. -/
theorem IsLocalLanguage.transpose {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsLocalLanguage (Picture.transpose '' L) := by
  rcases hL with ⟨Θ, rfl⟩
  exact ⟨Tile.transpose '' Θ,
    localLanguage_image_invol Picture.transpose Tile.transpose
      Picture.transpose_transpose Tile.transpose_transpose
      (fun p r c => ⟨c, r, window_transpose p r c⟩) Θ⟩

/-- Local picture languages are closed under vertical reflection. -/
theorem IsLocalLanguage.reverseRows {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsLocalLanguage (Picture.reverseRows '' L) := by
  rcases hL with ⟨Θ, rfl⟩
  exact ⟨Tile.reverseRows '' Θ,
    localLanguage_image_invol Picture.reverseRows Tile.reverseRows
      Picture.reverseRows_reverseRows Tile.reverseRows_reverseRows
      (fun p r c => ⟨r.rev, c, window_reverseRows p r c⟩) Θ⟩

/-- Local picture languages are closed under horizontal reflection. -/
theorem IsLocalLanguage.reverseCols {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsLocalLanguage (Picture.reverseCols '' L) := by
  have hEq : Picture.reverseCols '' L =
      Picture.transpose '' (Picture.reverseRows '' (Picture.transpose '' L)) := by
    simp only [Set.image_image]; rfl
  rw [hEq]
  exact hL.transpose.reverseRows.transpose

/-- Local picture languages are closed under 90-degree clockwise rotation. -/
theorem IsLocalLanguage.rotate90 {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsLocalLanguage (Picture.rotate90 '' L) := by
  have hEq : Picture.rotate90 '' L = Picture.transpose '' (Picture.reverseRows '' L) := by
    simp only [Set.image_image]; rfl
  rw [hEq]
  exact hL.reverseRows.transpose

/-! ### Closure of `REC` under symmetries, boolean operations, and finite languages -/

theorem isRecognizable_empty : IsRecognizable (∅ : Set (Picture α)) := by
  refine ⟨Empty, { tiles := ∅, proj := Empty.elim }, Set.ext fun p => ?_⟩
  simp only [TilingSystem.mem_language, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro q hq _
  exact hq ⟨0, by omega⟩ ⟨0, by omega⟩

/-- The universal nonempty picture language `α⁺⁺` is recognizable if and only if `α` is finite. -/
theorem isRecognizable_nonemptyUniv_iff : IsRecognizable (nonemptyUniv α) ↔ Finite α := by
  constructor
  · rintro ⟨Γ, T, hT⟩
    have := T.finite
    refine Finite.of_surjective T.proj fun a => ?_
    obtain ⟨q, _, hq⟩ : single a ∈ T.language := hT.symm ▸ isNonempty_single a
    have hr : q.rows = 1 := congrArg Picture.rows hq
    have hc : q.cols = 1 := congrArg Picture.cols hq
    exact ⟨q.entry ⟨0, by omega⟩ ⟨0, by omega⟩, by
      simpa [single] using entry_eq_of_eq hq ⟨0, by grind⟩ ⟨0, by grind⟩⟩
  · intro _
    exact IsRecognizable.of_local isLocalLanguage_nonemptyUniv

/-- The universal picture language `α**` is recognizable if and only if `α` is finite. -/
theorem isRecognizable_univ_iff : IsRecognizable (Set.univ : Set (Picture α)) ↔ Finite α := by
  constructor
  · intro h
    exact isRecognizable_nonemptyUniv_iff.1
      (h.of_eq_on_isNonempty fun p hp => by simp [nonemptyUniv, hp])
  · intro _
    exact IsRecognizable.of_local isLocalLanguage_univ

private theorem isRecognizable_image_of_local
    (fα : Picture α → Picture α) (f₀ : ∀ {γ : Type}, Picture γ → Picture γ)
    (hf_map : ∀ {γ : Type} (π : γ → α) (p : Picture γ), fα (p.map π) = (f₀ p).map π)
    (hf_local : ∀ {γ : Type} (Θ : Set (Tile γ)),
      ∃ Θ', localLanguage Θ' = f₀ '' localLanguage Θ)
    {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (fα '' L) := by
  rcases hL with ⟨Γ, T, rfl⟩
  obtain ⟨Θ', hΘ'⟩ := hf_local T.tiles
  refine ⟨Γ, { finite := T.finite, tiles := Θ', proj := T.proj }, ?_⟩
  rw [TilingSystem.language, hΘ', TilingSystem.language, Set.image_image, Set.image_image]
  congr 1; funext q; exact (hf_map T.proj q).symm

/-- Recognizable picture languages are closed under transposition [GiammarresiRestivo1997]. -/
theorem IsRecognizable.transpose {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.transpose '' L) :=
  isRecognizable_image_of_local Picture.transpose Picture.transpose
    (fun π p => (map_transpose π p).symm)
    (fun Θ => ⟨Tile.transpose '' Θ,
      localLanguage_image_invol Picture.transpose Tile.transpose
        Picture.transpose_transpose Tile.transpose_transpose
        (fun p r c => ⟨c, r, window_transpose p r c⟩) Θ⟩)
    hL

/-- Recognizable picture languages are closed under vertical reflection
[GiammarresiRestivo1997]. -/
theorem IsRecognizable.reverseRows {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.reverseRows '' L) :=
  isRecognizable_image_of_local Picture.reverseRows Picture.reverseRows
    (fun π p => (map_reverseRows π p).symm)
    (fun Θ => ⟨Tile.reverseRows '' Θ,
      localLanguage_image_invol Picture.reverseRows Tile.reverseRows
        Picture.reverseRows_reverseRows Tile.reverseRows_reverseRows
        (fun p r c => ⟨r.rev, c, window_reverseRows p r c⟩) Θ⟩)
    hL

/-- Recognizable picture languages are closed under horizontal reflection
[GiammarresiRestivo1997]. -/
theorem IsRecognizable.reverseCols {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.reverseCols '' L) := by
  have hEq : Picture.reverseCols '' L =
      Picture.transpose '' (Picture.reverseRows '' (Picture.transpose '' L)) := by
    simp only [Set.image_image]; rfl
  rw [hEq]
  exact hL.transpose.reverseRows.transpose

/-- Recognizable picture languages are closed under 90-degree clockwise rotation
[GiammarresiRestivo1997]. -/
theorem IsRecognizable.rotate90 {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.rotate90 '' L) := by
  have hEq : Picture.rotate90 '' L = Picture.transpose '' (Picture.reverseRows '' L) := by
    simp only [Set.image_image]; rfl
  rw [hEq]
  exact hL.reverseRows.transpose

private theorem option_map_disjoint {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    (hdisj : ∀ x y, f₁ x ≠ f₂ y) {a : Option γ₁} {b : Option γ₂}
    (h : a.map f₁ = b.map f₂) : a = none ∧ b = none := by
  cases a <;> cases b <;> simp_all

private theorem tile_map_disjoint {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    (hdisj : ∀ x y, f₁ x ≠ f₂ y) {t₁ : Tile γ₁} {t₂ : Tile γ₂}
    (hne : t₁ ≠ Tile.allBorder) : t₁.map f₁ ≠ t₂.map f₂ := fun h =>
  hne (Tile.ext
    (option_map_disjoint hdisj (congrArg Tile.topLeft h)).1
    (option_map_disjoint hdisj (congrArg Tile.topRight h)).1
    (option_map_disjoint hdisj (congrArg Tile.bottomLeft h)).1
    (option_map_disjoint hdisj (congrArg Tile.bottomRight h)).1)

private theorem tile_map_injective {γ δ : Type*} {f : γ → δ} (hf : Function.Injective f) :
    Function.Injective (Tile.map f) := fun _ _ h =>
  Tile.ext
    (Option.map_injective hf (congrArg Tile.topLeft h))
    (Option.map_injective hf (congrArg Tile.topRight h))
    (Option.map_injective hf (congrArg Tile.bottomLeft h))
    (Option.map_injective hf (congrArg Tile.bottomRight h))

private theorem tag_eq_of_option_map {γ Γ δ : Type*} (f : γ → Γ) {tag : Γ → δ} {d : δ}
    (h : ∀ a, tag (f a) = d) {x : Γ} {o : Option γ} (ho : o.map f = some x) :
    tag x = d := by
  cases o <;> grind

private theorem tag_eq_of_option_map_pair {γ Γ δ : Type*} (f : γ → Γ) (tag : Γ → δ) {d : δ}
    (hf : ∀ a, tag (f a) = d) {o₁ o₂ : Option γ} {x y : Γ}
    (h1 : o₁.map f = some x) (h2 : o₂.map f = some y) : tag x = tag y :=
  (tag_eq_of_option_map f hf h1).trans (tag_eq_of_option_map f hf h2).symm

private theorem const_along_fin {n : ℕ} {δ : Type*} (hn : 0 < n) (f : Fin n → δ)
    (hstep : ∀ i (hi : i + 1 < n), f ⟨i, by omega⟩ = f ⟨i + 1, hi⟩) (i : Fin n) :
    f i = f ⟨0, hn⟩ := by
  suffices ∀ k (hk : k < n), f ⟨k, hk⟩ = f ⟨0, hn⟩ from this i.val i.isLt
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => exact fun hk => (hstep k hk).symm.trans (ih (by omega))

private theorem col_tag_const {Γ δ : Type*} {q : Picture Γ} (hqr : 0 < q.rows) (tag : Γ → δ)
    (hvert : ∀ (r : Fin (q.rows + 1)) (c : Fin (q.cols + 1)) (x y : Γ),
      (q.window r c).topRight = some x → (q.window r c).bottomRight = some y → tag x = tag y)
    (r : Fin q.rows) (c : Fin q.cols) :
    tag (q.entry r c) = tag (q.entry ⟨0, hqr⟩ c) :=
  const_along_fin hqr (fun i => tag (q.entry i c)) (fun i hi =>
    hvert ⟨i + 1, by omega⟩ ⟨c.val, by omega⟩ _ _ (by grind) (by grind)) r

private theorem exists_map_eq_of_entries {γ Γ : Type*} (inj : γ → Γ) (q : Picture Γ)
    (hex : ∀ (r : Fin q.rows) (c : Fin q.cols), ∃ x : γ, q.entry r c = inj x) :
    ∃ q' : Picture γ, q'.rows = q.rows ∧ q'.cols = q.cols ∧ q'.map inj = q := by
  choose f hf using hex
  exact ⟨⟨q.rows, q.cols, q.empty_iff, f⟩, rfl, rfl, Picture.ext rfl rfl fun r c => (hf r c).symm⟩

/-- Recognizable picture languages are closed under union [GiammarresiRestivo1997]. -/
theorem IsRecognizable.union {L₁ L₂ : Set (Picture α)}
    (h₁ : IsRecognizable L₁) (h₂ : IsRecognizable L₂) :
    IsRecognizable (L₁ ∪ L₂) := by
  rcases h₁ with ⟨Γ₁, T₁, rfl⟩
  rcases h₂ with ⟨Γ₂, T₂, rfl⟩
  have := T₁.finite
  have := T₂.finite
  let Θ : Set (Tile (Γ₁ ⊕ Γ₂)) :=
    (Tile.map Sum.inl '' T₁.tiles) ∪ (Tile.map Sum.inr '' T₂.tiles)
  refine IsRecognizable.of_tilingOnNonempty Θ (Sum.elim T₁.proj T₂.proj) fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    have hside {γ : Type} (inj : γ → Γ₁ ⊕ Γ₂) (b : Bool) (hb : ∀ a, (inj a).isLeft = b)
        {t : Tile γ} {w : Tile (Γ₁ ⊕ Γ₂)} (ht : t.map inj = w) :
        (∀ x, w.bottomLeft = some x → x.isLeft = b) ∧
        (∀ x, w.topRight = some x → x.isLeft = b) ∧
        (∀ x, w.bottomRight = some x → x.isLeft = b) :=
      ⟨fun _ h => tag_eq_of_option_map inj hb (by rw [← ht] at h; exact h),
       fun _ h => tag_eq_of_option_map inj hb (by rw [← ht] at h; exact h),
       fun _ h => tag_eq_of_option_map inj hb (by rw [← ht] at h; exact h)⟩
    have hrow_eq (r : Fin q.rows) (c : Fin q.cols) :
        (q.entry r c).isLeft = (q.entry r ⟨0, hqc⟩).isLeft :=
      const_along_fin hqc (fun j => (q.entry r j).isLeft) (fun j hj => by
        rcases hqw ⟨r.val, by omega⟩ ⟨j + 1, by omega⟩ with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
        · have ⟨hbl, _, hbr⟩ := hside Sum.inl true (fun _ => rfl) ht
          exact (hbl _ (by grind)).trans (hbr _ (by grind)).symm
        · have ⟨hbl, _, hbr⟩ := hside Sum.inr false (fun _ => rfl) ht
          exact (hbl _ (by grind)).trans (hbr _ (by grind)).symm) c
    have hcol_eq (r : Fin q.rows) :
        (q.entry r ⟨0, hqc⟩).isLeft = (q.entry ⟨0, hqr⟩ ⟨0, hqc⟩).isLeft :=
      col_tag_const hqr Sum.isLeft (fun i j _ _ htr hbr => by
        rcases hqw i j with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
        · have ⟨_, h1, h2⟩ := hside Sum.inl true (fun _ => rfl) ht
          exact (h1 _ htr).trans (h2 _ hbr).symm
        · have ⟨_, h1, h2⟩ := hside Sum.inr false (fun _ => rfl) ht
          exact (h1 _ htr).trans (h2 _ hbr).symm) r ⟨0, hqc⟩
    have hextract {γ : Type} (inj : γ → Γ₁ ⊕ Γ₂) (T' : TilingSystem α γ)
        (hproj : ∀ x, Sum.elim T₁.proj T₂.proj (inj x) = T'.proj x)
        (hmem : ∀ t : Tile γ, t ≠ Tile.allBorder → t.map inj ∈ Θ → t ∈ T'.tiles)
        (hex : ∀ (r : Fin q.rows) (c : Fin q.cols), ∃ x : γ, q.entry r c = inj x) :
        q.map (Sum.elim T₁.proj T₂.proj) ∈ T'.language := by
      obtain ⟨q', hq'r, hq'c, hq'⟩ := exists_map_eq_of_entries inj q hex
      refine ⟨q', fun r c => hmem _ (window_ne_allBorder_of_isNonempty ⟨hq'r ▸ hqr, hq'c ▸ hqc⟩ r c)
        (by rw [← window_map inj q' r c, window_eq_of_eq hq' r c]; exact hqw _ _), ?_⟩
      rw [← hq', Picture.map_comp]
      exact Picture.ext rfl rfl fun _ _ => (hproj _).symm
    cases h0 : (q.entry ⟨0, hqr⟩ ⟨0, hqc⟩).isLeft
    · right
      refine hextract Sum.inr T₂ (fun _ => rfl) (fun t hne hw => ?_) fun r c => ?_
      · rcases hw with ⟨_, _, hteq⟩ | ⟨t₂, ht₂, hteq⟩
        · exact (tile_map_disjoint (fun _ _ => Sum.inl_ne_inr.symm) hne hteq.symm).elim
        · exact tile_map_injective Sum.inr_injective hteq ▸ ht₂
      · have h : (q.entry r c).isLeft = false := (hrow_eq r c).trans ((hcol_eq r).trans h0)
        cases hc : q.entry r c with | inl _ => simp [hc] at h | inr b => exact ⟨b, rfl⟩
    · left
      refine hextract Sum.inl T₁ (fun _ => rfl) (fun t hne hw => ?_) fun r c => ?_
      · rcases hw with ⟨t₁, ht₁, hteq⟩ | ⟨_, _, hteq⟩
        · exact tile_map_injective Sum.inl_injective hteq ▸ ht₁
        · exact (tile_map_disjoint (fun _ _ => Sum.inl_ne_inr) hne hteq.symm).elim
      · have h : (q.entry r c).isLeft = true := (hrow_eq r c).trans ((hcol_eq r).trans h0)
        cases hc : q.entry r c with | inl a => exact ⟨a, rfl⟩ | inr _ => simp [hc] at h
  · rintro (⟨q₁, hqw, rfl⟩ | ⟨q₂, hqw, rfl⟩)
    · exact ⟨q₁.map Sum.inl, fun r c => Or.inl ⟨q₁.window r c, hqw r c, (window_map _ _ _ _).symm⟩,
        rfl⟩
    · exact ⟨q₂.map Sum.inr, fun r c => Or.inr ⟨q₂.window r c, hqw r c, (window_map _ _ _ _).symm⟩,
        rfl⟩

/-- Recognizable picture languages are closed under intersection [GiammarresiRestivo1997]. -/
theorem IsRecognizable.inter {L₁ L₂ : Set (Picture α)}
    (h₁ : IsRecognizable L₁) (h₂ : IsRecognizable L₂) :
    IsRecognizable (L₁ ∩ L₂) := by
  rcases h₁ with ⟨Γ₁, T₁, rfl⟩
  rcases h₂ with ⟨Γ₂, T₂, rfl⟩
  have := T₁.finite
  have := T₂.finite
  let Γ := {ab : Γ₁ × Γ₂ // T₁.proj ab.1 = T₂.proj ab.2}
  let Θ : Set (Tile Γ) :=
    {t | t.map (fun x => x.val.1) ∈ T₁.tiles ∧ t.map (fun x => x.val.2) ∈ T₂.tiles}
  refine ⟨Γ, { tiles := Θ, proj := fun x => T₁.proj x.val.1 }, Set.ext fun p => ?_⟩
  constructor
  · rintro ⟨q, hqw, rfl⟩
    exact ⟨⟨q.map (fun x => x.val.1), fun r c => (window_map _ q r c).symm ▸ (hqw r c).1, rfl⟩,
      ⟨q.map (fun x => x.val.2), fun r c => (window_map _ q r c).symm ▸ (hqw r c).2,
        ext_nat rfl rfl fun r c hr hc => by
          simpa [Picture.map] using (q.entry ⟨r, hr⟩ ⟨c, hc⟩).property.symm⟩⟩
  · rintro ⟨⟨q₁, hq₁w, hq₁p⟩, ⟨q₂, hq₂w, hq₂p⟩⟩
    have heq : q₁.map T₁.proj = q₂.map T₂.proj := hq₁p.trans hq₂p.symm
    have hr : q₁.rows = q₂.rows := congrArg Picture.rows heq
    have hc : q₁.cols = q₂.cols := congrArg Picture.cols heq
    let q : Picture Γ :=
      ⟨q₁.rows, q₁.cols, q₁.empty_iff, fun r c =>
        ⟨(q₁.entry r c, q₂.entry (r.cast hr) (c.cast hc)), entry_eq_of_eq heq r c⟩⟩
    have hq₁ : q.map (fun x => x.val.1) = q₁ := rfl
    have hq₂ : q.map (fun x => x.val.2) = q₂ := Picture.ext hr hc fun _ _ => rfl
    refine ⟨q, fun r c => ⟨?_, ?_⟩, hq₁p⟩
    · rw [← window_map, window_eq_of_eq hq₁ r c]; exact hq₁w _ _
    · rw [← window_map, window_eq_of_eq hq₂ r c]; exact hq₂w _ _

/-- Recognizable picture languages are closed under finite unions. -/
theorem IsRecognizable.iUnion {ι : Type*} [Finite ι] {L : ι → Set (Picture α)}
    (h : ∀ i, IsRecognizable (L i)) : IsRecognizable (⋃ i, L i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, IsRecognizable (⋃ i ∈ s, L i) := fun s =>
    Finset.induction_on s (by simpa using isRecognizable_empty) fun a s _ ih => by
      simpa [Set.biUnion_insert] using (h a).union ih
  simpa using hfin Finset.univ

/-! ### Shared horizontal slicing and seam-tile helpers -/

/-- Horizontal column slice `[a, b)` of a picture `q` with `a < b ≤ q.cols`. -/
@[expose] def sliceCols {Γ : Type*} (q : Picture Γ)
    (a b : ℕ) (hab : a < b) (hb : b ≤ q.cols) : Picture Γ where
  rows := q.rows
  cols := b - a
  empty_iff := by grind
  entry r c := q.entry r ⟨a + c.val, by omega⟩

@[simp, scoped grind =] theorem sliceCols_rows {Γ : Type*} (q : Picture Γ)
    (a b : ℕ) (hab : a < b) (hb : b ≤ q.cols) :
    (sliceCols q a b hab hb).rows = q.rows := rfl

@[simp, scoped grind =] theorem sliceCols_cols {Γ : Type*} (q : Picture Γ)
    (a b : ℕ) (hab : a < b) (hb : b ≤ q.cols) :
    (sliceCols q a b hab hb).cols = b - a := rfl

/-- Entry of `sliceCols q a b hab hb` at `(r, c)`. -/
@[simp, scoped grind =] theorem sliceCols_entry {Γ : Type*} (q : Picture Γ)
    (a b : ℕ) (hab : a < b) (hb : b ≤ q.cols) (r : Fin q.rows) (c : Fin (b - a)) :
    (sliceCols q a b hab hb).entry r c = q.entry r ⟨a + c.val, by omega⟩ := rfl

/-- Any column slice `[a, b)` of `q` is nonempty (since `a < b ≤ q.cols` forces `0 < q.rows`). -/
@[simp] theorem isNonempty_sliceCols {Γ : Type*} (q : Picture Γ)
    (a b : ℕ) (hab : a < b) (hb : b ≤ q.cols) :
    (sliceCols q a b hab hb).IsNonempty := by
  grind

/-- Slicing a nonempty picture across all columns `[0, q.cols)` recovers `q`. -/
theorem sliceCols_zero_cols {Γ : Type*} (q : Picture Γ) (hq : q.IsNonempty) :
    sliceCols q 0 q.cols hq.2 le_rfl = q :=
  Picture.ext rfl (Nat.sub_zero _) fun r c => by grind [Fin.val_cast]

/-- Concatenating adjacent column slices `[a, k)` and `[k, b)` produces the slice `[a, b)`. -/
theorem colConcat_sliceCols {Γ : Type*} (q : Picture Γ)
    {a k b : ℕ} (hak : a < k) (hkb : k < b) (hb : b ≤ q.cols) :
    (sliceCols q a k hak (by omega)).colConcat (sliceCols q k b hkb hb) rfl =
      sliceCols q a b (by omega) hb :=
  ext_nat rfl (by grind) fun r c hr hc => by
    by_cases hlt : c < k - a <;> grind [Fin.val_cast]

/-- Splitting a picture at column `0 < k < q.cols` into `[0, k)` and `[k, q.cols)` recovers `q`
by column concatenation. -/
theorem colConcat_sliceCols_split {Γ : Type*} (q : Picture Γ)
    {k : ℕ} (hk1 : 0 < k) (hk2 : k < q.cols) :
    (sliceCols q 0 k hk1 (by omega)).colConcat
      (sliceCols q k q.cols hk2 le_rfl) rfl = q :=
  (colConcat_sliceCols q hk1 hk2 le_rfl).trans (sliceCols_zero_cols q (by grind))

private theorem sliceCols_bordered_interior {Γ : Type*} (q : Picture Γ)
    {a b : ℕ} (hab : a < b) (hb : b ≤ q.cols)
    (r : Fin (q.rows + 2)) {c : Fin (b - a + 2)} (hc1 : 0 < c.val) (hc2 : c.val ≤ b - a) :
    (sliceCols q a b hab hb).bordered r c = q.bordered r ⟨a + c.val, by omega⟩ := by
  by_cases hr : 0 < r.val ∧ r.val ≤ q.rows <;> grind

private def ColSeam {γ₁ γ₂ Γ : Type*} (f₁ : γ₁ → Γ) (f₂ : γ₂ → Γ)
    (Θ₁ : Set (Tile γ₁)) (Θ₂ : Set (Tile γ₂)) (t : Tile Γ) : Prop :=
  ∃ (tl₁ bl₁ : Option γ₁) (tr₂ br₂ : Option γ₂),
    t = ⟨tl₁.map f₁, tr₂.map f₂, bl₁.map f₁, br₂.map f₂⟩ ∧
    (tl₁.isSome ∨ bl₁.isSome) ∧
    (tl₁.isNone ↔ tr₂.isNone) ∧ (bl₁.isNone ↔ br₂.isNone) ∧
    (⟨tl₁, none, bl₁, none⟩ : Tile γ₁) ∈ Θ₁ ∧
    (⟨none, tr₂, none, br₂⟩ : Tile γ₂) ∈ Θ₂

private theorem colSeam_ne_left_border {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t : Tile Γ}
    (h : ColSeam f₁ f₂ Θ₁ Θ₂ t) (htl : t.topLeft = none) (hbl : t.bottomLeft = none) : False := by
  rcases h with ⟨tl₁, bl₁, _, _, rfl, hsome, _, _, _, _⟩
  cases tl₁ <;> cases bl₁ <;> simp at htl hbl hsome

private theorem colSeam_ne_right_border {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t : Tile Γ}
    (h : ColSeam f₁ f₂ Θ₁ Θ₂ t) (htr : t.topRight = none) (hbr : t.bottomRight = none) :
    False := by
  rcases h with ⟨tl₁, bl₁, tr₂, br₂, rfl, hsome, htop, hbot, _, _⟩
  cases tr₂ <;> cases br₂ <;> cases tl₁ <;> cases bl₁ <;> simp at htr hbr hsome htop hbot

private theorem colSeam_ne_map_left {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    (hdisj : ∀ x y, f₁ x ≠ f₂ y) {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t₀ : Tile γ₁} :
    ¬ ColSeam f₁ f₂ Θ₁ Θ₂ (t₀.map f₁) := by
  rintro ⟨tl₁, bl₁, tr₂, br₂, ht, hsome, htop, hbot, _, _⟩
  have htr := (option_map_disjoint hdisj (congrArg Tile.topRight ht)).2
  have hbr := (option_map_disjoint hdisj (congrArg Tile.bottomRight ht)).2
  subst htr hbr
  cases tl₁ <;> cases bl₁ <;> simp at hsome htop hbot

private theorem colSeam_ne_map_right {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    (hdisj : ∀ x y, f₁ x ≠ f₂ y) {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t₀ : Tile γ₂} :
    ¬ ColSeam f₁ f₂ Θ₁ Θ₂ (t₀.map f₂) := by
  rintro ⟨tl₁, bl₁, _, _, ht, hsome, _, _, _, _⟩
  have htl := (option_map_disjoint hdisj (congrArg Tile.topLeft ht).symm).1
  have hbl := (option_map_disjoint hdisj (congrArg Tile.bottomLeft ht).symm).1
  subst htl hbl
  simp at hsome

private theorem colSeam_extract_left {γ₁ γ₂ Γ : Type*} {f₁ f₁' : γ₁ → Γ} {f₂ : γ₂ → Γ}
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t : Tile Γ}
    (h : ColSeam f₁ f₂ Θ₁ Θ₂ t) (q₁ : Picture γ₁) (r : Fin (q₁.rows + 1))
    (hcancel : ∀ o₁ o₂ : Option γ₁, o₁.map f₁' = o₂.map f₁ → o₁ = o₂)
    (htl : t.topLeft = (q₁.window r ⟨q₁.cols, by omega⟩).topLeft.map f₁')
    (hbl : t.bottomLeft = (q₁.window r ⟨q₁.cols, by omega⟩).bottomLeft.map f₁') :
    q₁.window r ⟨q₁.cols, by omega⟩ ∈ Θ₁ := by
  rcases h with ⟨tl₁, bl₁, _, _, rfl, _, _, _, hT₁, _⟩
  have h1 := hcancel _ _ htl.symm
  have h2 := hcancel _ _ hbl.symm
  rwa [show q₁.window r ⟨q₁.cols, by omega⟩ = ⟨tl₁, none, bl₁, none⟩ by ext1 <;> grind]

private theorem colSeam_extract_right {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ f₂' : γ₂ → Γ}
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t : Tile Γ}
    (h : ColSeam f₁ f₂ Θ₁ Θ₂ t) (q₂ : Picture γ₂) (r : Fin (q₂.rows + 1))
    (hcancel : ∀ o₁ o₂ : Option γ₂, o₁.map f₂' = o₂.map f₂ → o₁ = o₂)
    (htr : t.topRight = (q₂.window r ⟨0, by omega⟩).topRight.map f₂')
    (hbr : t.bottomRight = (q₂.window r ⟨0, by omega⟩).bottomRight.map f₂') :
    q₂.window r ⟨0, by omega⟩ ∈ Θ₂ := by
  rcases h with ⟨_, _, tr₂, br₂, rfl, _, _, _, _, hT₂⟩
  have h1 := hcancel _ _ htr.symm
  have h2 := hcancel _ _ hbr.symm
  rwa [show q₂.window r ⟨0, by omega⟩ = ⟨none, tr₂, none, br₂⟩ by ext1 <;> grind]

private theorem colSeam_of_window {γ₁ γ₂ Γ : Type*} (f₁ : γ₁ → Γ) (f₂ : γ₂ → Γ)
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)}
    {q₁ : Picture γ₁} {q₂ : Picture γ₂} (hq₁ne : q₁.IsNonempty)
    (hrows : q₁.rows = q₂.rows) (r : Fin (q₁.rows + 1))
    (h1 : q₁.window r ⟨q₁.cols, by omega⟩ ∈ Θ₁)
    (h2 : q₂.window (r.cast (by omega)) ⟨0, by omega⟩ ∈ Θ₂) :
    ColSeam f₁ f₂ Θ₁ Θ₂
      ⟨(q₁.window r ⟨q₁.cols, by omega⟩).topLeft.map f₁,
       (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).topRight.map f₂,
       (q₁.window r ⟨q₁.cols, by omega⟩).bottomLeft.map f₁,
       (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).bottomRight.map f₂⟩ := by
  refine ⟨_, _, _, _, rfl, window_left_isSome q₁ r hq₁ne.2,
    by simp only [Option.isNone_iff_eq_none]; grind,
    by simp only [Option.isNone_iff_eq_none]; grind, ?_, ?_⟩
  · rwa [show (⟨_, none, _, none⟩ : Tile γ₁) = q₁.window r ⟨q₁.cols, by omega⟩ by ext1 <;> grind]
  · rwa [show (⟨none, _, none, _⟩ : Tile γ₂) = q₂.window (r.cast (by omega)) ⟨0, by omega⟩ by
      ext1 <;> grind]

private theorem window_colConcat_right_sub {Γ : Type*} (p q : Picture Γ) (h : p.rows = q.rows)
    (r : Fin (p.rows + 1)) {c : Fin (p.cols + q.cols + 1)} (hc : p.cols < c.val) :
    (p.colConcat q h).window r c =
      q.window (r.cast (by omega)) ⟨c.val - p.cols, by omega⟩ := by
  have hEq : (⟨p.cols + (c.val - p.cols), by omega⟩ : Fin (p.cols + q.cols + 1)) = c :=
    Fin.ext (by grind)
  exact (congrArg ((p.colConcat q h).window r) hEq.symm).trans
    (window_colConcat_right p q h r (c := ⟨c.val - p.cols, by omega⟩) (by grind))

private theorem exists_map_eq_sliceCols {γ Γ : Type*} (inj : γ → Γ)
    (q : Picture Γ) {a b : ℕ} (hab : a < b) (hb : b ≤ q.cols)
    (hex : ∀ (r : Fin q.rows) (c : Fin (b - a)),
      ∃ x : γ, q.entry r ⟨a + c.val, by omega⟩ = inj x) :
    ∃ q' : Picture γ, q'.rows = q.rows ∧ q'.cols = b - a ∧
      q'.map inj = sliceCols q a b hab hb :=
  exists_map_eq_of_entries inj (sliceCols q a b hab hb) hex

private theorem window_colConcat_map_seam {γ₁ γ₂ Γ : Type*} (f₁ : γ₁ → Γ) (f₂ : γ₂ → Γ)
    (q₁ : Picture γ₁) (q₂ : Picture γ₂) (h : q₁.rows = q₂.rows) (r : Fin (q₁.rows + 1)) :
    ((q₁.map f₁).colConcat (q₂.map f₂) h).window r
        ⟨q₁.cols, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ =
      ⟨(q₁.window r ⟨q₁.cols, by omega⟩).topLeft.map f₁,
       (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).topRight.map f₂,
       (q₁.window r ⟨q₁.cols, by omega⟩).bottomLeft.map f₁,
       (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).bottomRight.map f₂⟩ := by
  ext1 <;> grind [Fin.val_cast]

/-- A constant-tag column slice `[a, b)` of `q` whose left and right boundaries each sit either on
an outer border of `q` or on a valid `ColSeam` forms a valid local picture for its component tile
set `Θ`. Shared by both `IsRecognizable.colConcat` and `IsRecognizable.colPlus`. -/
private theorem sliceCols_isLocal_of_seam {γ Γ : Type} {q : Picture Γ}
    {a b : ℕ} (hab : a < b) (hb : b ≤ q.cols)
    {q_sub : Picture γ} (f : γ → Γ) (Θ : Set (Tile γ))
    (hsub_eq : q_sub.map f = sliceCols q a b hab hb)
    (hmap : ∀ (r : Fin (q.rows + 1)) (c : Fin (q.cols + 1)) (t : Tile γ),
      q.window r c = t.map f → t ∈ Θ)
    (hleft : a = 0 ∨ ∀ r : Fin (q.rows + 1),
      ∃ (γ₁ : Type) (f₁ : γ₁ → Γ) (f₂ : γ → Γ) (Θ₁ : Set (Tile γ₁)),
        ColSeam f₁ f₂ Θ₁ Θ (q.window r ⟨a, by omega⟩) ∧
        ∀ o₁ o₂ : Option γ, o₁.map f = o₂.map f₂ → o₁ = o₂)
    (hright : b = q.cols ∨ ∀ r : Fin (q.rows + 1),
      ∃ (γ₂ : Type) (f₁ : γ → Γ) (f₂ : γ₂ → Γ) (Θ₂ : Set (Tile γ₂)),
        ColSeam f₁ f₂ Θ Θ₂ (q.window r ⟨b, by omega⟩) ∧
        ∀ o₁ o₂ : Option γ, o₁.map f = o₂.map f₁ → o₁ = o₂) :
    q_sub.IsLocal Θ := by
  have hrows : q_sub.rows = q.rows := congrArg Picture.rows hsub_eq
  have hcols : q_sub.cols = b - a := congrArg Picture.cols hsub_eq
  have hb_in (i : Fin (q_sub.rows + 2)) {j : Fin (q_sub.cols + 2)}
      (hj1 : 0 < j.val) (hj2 : j.val ≤ q_sub.cols) :
      q.bordered ⟨i.val, by omega⟩ ⟨a + j.val, by omega⟩ = (q_sub.bordered i j).map f := by
    rw [← bordered_map, bordered_eq_of_eq hsub_eq i j]
    exact (sliceCols_bordered_interior q hab hb ⟨i.val, by omega⟩
      (c := ⟨j.val, by omega⟩) hj1 (by grind)).symm
  intro r c
  let rq : Fin (q.rows + 1) := ⟨r.val, by omega⟩
  by_cases hc0 : c.val = 0
  · rw [show c = ⟨0, by omega⟩ from Fin.ext hc0]
    have h1 := hb_in ⟨r.val, by omega⟩ (j := ⟨1, by omega⟩) Nat.zero_lt_one (by dsimp only; omega)
    have h2 := hb_in ⟨r.val + 1, by omega⟩ (j := ⟨1, by omega⟩) Nat.zero_lt_one
      (by dsimp only; omega)
    clear hb_in
    rcases hleft with rfl | hseam
    · refine hmap rq ⟨0, by omega⟩ _ (Tile.ext ?_ h1 ?_ h2)
      · exact (q.bordered_left _).trans (congrArg (Option.map f) (q_sub.bordered_left _)).symm
      · exact (q.bordered_left ⟨r.val + 1, by omega⟩).trans
          (congrArg (Option.map f) (q_sub.bordered_left ⟨r.val + 1, by omega⟩)).symm
    · obtain ⟨_, _, _, _, hsm, hcancel⟩ := hseam rq
      exact colSeam_extract_right hsm q_sub r hcancel h1 h2
  · by_cases hclt : c.val < q_sub.cols
    · have h1 := hb_in ⟨r.val, by omega⟩ (j := ⟨c.val, by omega⟩) (by dsimp only; omega)
        (by dsimp only; omega)
      have h2 := hb_in ⟨r.val, by omega⟩ (j := ⟨c.val + 1, by omega⟩) (by dsimp only; omega)
        (by dsimp only; omega)
      have h3 := hb_in ⟨r.val + 1, by omega⟩ (j := ⟨c.val, by omega⟩) (by dsimp only; omega)
        (by dsimp only; omega)
      have h4 := hb_in ⟨r.val + 1, by omega⟩ (j := ⟨c.val + 1, by omega⟩) (by dsimp only; omega)
        (by dsimp only; omega)
      clear hb_in
      exact hmap rq ⟨a + c.val, by omega⟩ _ (Tile.ext h1 h2 h3 h4)
    · have hclt' := c.isLt
      rw [show c = ⟨q_sub.cols, by omega⟩ from Fin.ext (by dsimp only; omega)]
      have h1 := hb_in ⟨r.val, by omega⟩ (j := ⟨q_sub.cols, by omega⟩) (by dsimp only; omega) le_rfl
      have h2 := hb_in ⟨r.val + 1, by omega⟩ (j := ⟨q_sub.cols, by omega⟩) (by dsimp only; omega)
        le_rfl
      clear hb_in
      rcases hright with hbq | hseam
      · refine hmap rq ⟨q.cols, by omega⟩ _ (Tile.ext ?_ ?_ ?_ ?_)
        · exact (congrArg (q.bordered _) (Fin.ext (by dsimp only; omega))).trans h1
        · exact (q.bordered_right _).trans (congrArg (Option.map f) (q_sub.bordered_right _)).symm
        · exact (congrArg (q.bordered _) (Fin.ext (by dsimp only; omega))).trans h2
        · exact (q.bordered_right ⟨r.val + 1, by omega⟩).trans
            (congrArg (Option.map f) (q_sub.bordered_right ⟨r.val + 1, by omega⟩)).symm
      · obtain ⟨_, _, _, _, hsm, hcancel⟩ := hseam rq
        exact colSeam_extract_left hsm q_sub r hcancel
          ((congrArg (q.bordered _) (Fin.ext (by dsimp only; omega))).trans h1)
          ((congrArg (q.bordered _) (Fin.ext (by dsimp only; omega))).trans h2)

/-! ### Closure of `REC` under column and row concatenation -/

/-- Recognizable picture languages are closed under horizontal (column) concatenation
`L₁ ⊘ L₂` [GiammarresiRestivo1997]. -/
theorem IsRecognizable.colConcat {L₁ L₂ : Set (Picture α)}
    (h₁ : IsRecognizable L₁) (h₂ : IsRecognizable L₂) :
    IsRecognizable (colConcatLang L₁ L₂) := by
  rcases h₁ with ⟨Γ₁, T₁, rfl⟩
  rcases h₂ with ⟨Γ₂, T₂, rfl⟩
  have := T₁.finite
  have := T₂.finite
  let Γ := Γ₁ ⊕ Γ₂
  let LeftTile (t : Tile Γ) : Prop :=
    ∃ t₁ ∈ T₁.tiles, t = t₁.map Sum.inl ∧ (t₁.topRight.isSome ∨ t₁.bottomRight.isSome)
  let SeamTile (t : Tile Γ) : Prop := ColSeam Sum.inl Sum.inr T₁.tiles T₂.tiles t
  let RightTile (t : Tile Γ) : Prop :=
    ∃ t₂ ∈ T₂.tiles, t = t₂.map Sum.inr ∧ (t₂.topLeft.isSome ∨ t₂.bottomLeft.isSome)
  let Θ : Set (Tile Γ) := {t | LeftTile t ∨ SeamTile t ∨ RightTile t}
  refine IsRecognizable.of_tilingOnNonempty Θ (Sum.elim T₁.proj T₂.proj) fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    have hcol0 : (q.entry ⟨0, hqr⟩ ⟨0, hqc⟩).isLeft = true := by
      rcases hqw ⟨0, by omega⟩ ⟨0, by omega⟩ with ⟨_, _, ht, _⟩ | hsm | ⟨t₂, _, ht, hsome⟩
      · exact tag_eq_of_option_map Sum.inl (fun _ => rfl)
          ((congrArg Tile.bottomRight ht).symm.trans (q.bordered_interior ⟨0, hqr⟩ ⟨0, hqc⟩))
      · exact (colSeam_ne_left_border hsm (q.bordered_top ⟨0, by omega⟩)
          (q.bordered_left ⟨1, by omega⟩)).elim
      · have h1 := Option.map_eq_none_iff.1
          ((congrArg Tile.topLeft ht).symm.trans (q.bordered_top ⟨0, by omega⟩))
        have h2 := Option.map_eq_none_iff.1
          ((congrArg Tile.bottomLeft ht).symm.trans (q.bordered_left ⟨1, by omega⟩))
        simp [h1, h2] at hsome
    have hcolLast : (q.entry ⟨0, hqr⟩ ⟨q.cols - 1, by omega⟩).isLeft = false := by
      rcases hqw ⟨0, by omega⟩ ⟨q.cols, by omega⟩ with ⟨t₁, _, ht, hsome⟩ | hsm | ⟨_, _, ht, _⟩
      · have h1 := Option.map_eq_none_iff.1
          ((congrArg Tile.topRight ht).symm.trans (q.bordered_top ⟨q.cols + 1, by omega⟩))
        have h2 := Option.map_eq_none_iff.1
          ((congrArg Tile.bottomRight ht).symm.trans (q.bordered_right ⟨1, by omega⟩))
        simp [h1, h2] at hsome
      · exact (colSeam_ne_right_border hsm (q.bordered_top ⟨q.cols + 1, by omega⟩)
          (q.bordered_right ⟨1, by omega⟩)).elim
      · exact tag_eq_of_option_map Sum.inr (fun _ => rfl)
          ((congrArg Tile.bottomLeft ht).symm.trans
            (bordered_of_mem q (r := ⟨1, by omega⟩) (c := ⟨q.cols, by omega⟩)
              Nat.zero_lt_one hqr hqc le_rfl))
    have hcol_const := col_tag_const hqr Sum.isLeft fun r c _ _ htr hbr => by
      rcases hqw r c with ⟨_, _, ht, _⟩ | ⟨_, _, _, _, ht, _, _, _, _, _⟩ | ⟨_, _, ht, _⟩
      · exact tag_eq_of_option_map_pair Sum.inl Sum.isLeft (fun _ => rfl)
          ((congrArg Tile.topRight ht).symm.trans htr)
          ((congrArg Tile.bottomRight ht).symm.trans hbr)
      all_goals
        exact tag_eq_of_option_map_pair Sum.inr Sum.isLeft (fun _ => rfl)
          ((congrArg Tile.topRight ht).symm.trans htr)
          ((congrArg Tile.bottomRight ht).symm.trans hbr)
    have hno_rl (c : ℕ) (hc : c + 1 < q.cols)
        (hf : (q.entry ⟨0, hqr⟩ ⟨c, by omega⟩).isLeft = false) :
        (q.entry ⟨0, hqr⟩ ⟨c + 1, hc⟩).isLeft = false := by
      rcases hqw ⟨0, by omega⟩ ⟨c + 1, by omega⟩ with
        ⟨_, _, ht, _⟩ | ⟨_, _, _, _, ht, _, _, _, _, _⟩ | ⟨_, _, ht, _⟩
      case inr.inr =>
        exact tag_eq_of_option_map Sum.inr (fun _ => rfl)
          ((congrArg Tile.bottomRight ht).symm.trans (q.bordered_interior ⟨0, hqr⟩ ⟨c + 1, hc⟩))
      all_goals
        exact absurd (tag_eq_of_option_map Sum.inl (tag := Sum.isLeft) (fun _ => rfl)
          ((congrArg Tile.bottomLeft ht).symm.trans
            (q.bordered_interior ⟨0, hqr⟩ ⟨c, by omega⟩))) (by simp [hf])
    have hmono : ∀ c₁ c₂ (hc₁ : c₁ < q.cols) (hc₂ : c₂ < q.cols), c₁ ≤ c₂ →
        (q.entry ⟨0, hqr⟩ ⟨c₁, hc₁⟩).isLeft = false →
        (q.entry ⟨0, hqr⟩ ⟨c₂, hc₂⟩).isLeft = false := fun c₁ c₂ _ hc₂ hle hf => by
      induction hle with
      | refl => exact hf
      | @step m _ ih => exact hno_rl m hc₂ (ih (by omega))
    have hex_false : ∃ k, ∃ hk : k < q.cols, (q.entry ⟨0, hqr⟩ ⟨k, hk⟩).isLeft = false :=
      ⟨q.cols - 1, by omega, hcolLast⟩
    classical
    let k := Nat.find hex_false
    obtain ⟨hk_lt, hk_false⟩ := Nat.find_spec hex_false
    have hk_pos : 0 < k := by
      by_contra h0
      have hidx : (⟨k, hk_lt⟩ : Fin q.cols) = ⟨0, hqc⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hidx, hcol0] at hk_false
      cases hk_false
    obtain ⟨q₁, hq₁r, hq₁c, hq₁_slice⟩ := exists_map_eq_sliceCols Sum.inl q hk_pos (by omega)
      fun r c => by
        simp only [Nat.zero_add]
        have h : (q.entry r ⟨c.val, by omega⟩).isLeft = true := by
          rw [hcol_const]
          by_contra hf
          exact Nat.find_min hex_false (by omega : c.val < k) ⟨by omega, Bool.eq_false_iff.2 hf⟩
        cases hc : q.entry r ⟨c.val, by omega⟩ with
        | inl a => exact ⟨a, rfl⟩
        | inr _ => simp [hc] at h
    obtain ⟨q₂, hq₂r, hq₂c, hq₂_slice⟩ := exists_map_eq_sliceCols Sum.inr q hk_lt le_rfl
      fun r c => by
        have h : (q.entry r ⟨k + c.val, by omega⟩).isLeft = false := by
          rw [hcol_const]
          exact hmono k (k + c.val) hk_lt (by omega) (Nat.le_add_right _ _) hk_false
        cases hc : q.entry r ⟨k + c.val, by omega⟩ with
        | inl _ => simp [hc] at h
        | inr b => exact ⟨b, rfl⟩
    have hq₁₂r : q₁.rows = q₂.rows := hq₁r.trans hq₂r.symm
    have hq_eq : (q₁.map Sum.inl).colConcat (q₂.map Sum.inr) hq₁₂r = q :=
      (colConcat_congr hq₁_slice hq₂_slice).trans (colConcat_sliceCols_split q hk_pos hk_lt)
    have hseam (r : Fin (q.rows + 1)) : SeamTile (q.window r ⟨k, by omega⟩) := by
      have hw := hqw r ⟨k, by omega⟩
      have hwin : q.window r ⟨k, by omega⟩ =
          ⟨(q₁.window (r.cast (by omega)) ⟨q₁.cols, by omega⟩).topLeft.map Sum.inl,
           (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).topRight.map Sum.inr,
           (q₁.window (r.cast (by omega)) ⟨q₁.cols, by omega⟩).bottomLeft.map Sum.inl,
           (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).bottomRight.map Sum.inr⟩ :=
        (window_eq_of_eq hq_eq.symm r ⟨k, by omega⟩).trans
          ((congrArg₂ _ (Fin.ext rfl) (Fin.ext (by simp [hq₁c]))).trans
            (window_colConcat_map_seam (Sum.inl : Γ₁ → Γ) (Sum.inr : Γ₂ → Γ)
              q₁ q₂ hq₁₂r (r.cast (by omega))))
      rw [hwin] at hw
      rcases hw with ⟨_, _, ht, _⟩ | hsm | ⟨_, _, ht, _⟩
      · have htr := (option_map_disjoint (fun _ _ => Sum.inl_ne_inr)
          (congrArg Tile.topRight ht).symm).2
        have hbr := (option_map_disjoint (fun _ _ => Sum.inl_ne_inr)
          (congrArg Tile.bottomRight ht).symm).2
        have hR := window_right_isSome q₂ (r.cast (by omega))
          (c := ⟨0, by omega⟩) (by dsimp only; omega)
        rw [htr, hbr] at hR
        simp at hR
      · rwa [hwin]
      · have htl := (option_map_disjoint (fun _ _ => Sum.inl_ne_inr) (congrArg Tile.topLeft ht)).1
        have hbl := (option_map_disjoint (fun _ _ => Sum.inl_ne_inr)
          (congrArg Tile.bottomLeft ht)).1
        have hL := window_left_isSome q₁ (r.cast (by omega))
          (c := ⟨q₁.cols, by omega⟩) (by dsimp only; omega)
        rw [htl, hbl] at hL
        simp at hL
    have hq₁_loc : q₁.IsLocal T₁.tiles :=
      sliceCols_isLocal_of_seam hk_pos (by omega) Sum.inl T₁.tiles hq₁_slice
        (fun r c t hweq => by
          rcases hweq ▸ hqw r c with ⟨t₁, ht₁, hteq, _⟩ | hsm | ⟨_, _, hteq, _⟩
          · rwa [tile_map_injective Sum.inl_injective hteq]
          · exact (colSeam_ne_map_left (fun _ _ => Sum.inl_ne_inr) hsm).elim
          · exact (tile_map_disjoint (fun _ _ => Sum.inl_ne_inr) (fun hall =>
              window_ne_allBorder_of_isNonempty ⟨hqr, hqc⟩ r c (by
                rw [hweq, hall, Tile.map_allBorder])) hteq).elim)
        (Or.inl rfl)
        (Or.inr fun r => ⟨Γ₂, Sum.inl, Sum.inr, T₂.tiles, hseam r,
          fun _ _ h => Option.map_injective Sum.inl_injective h⟩)
    have hq₂_loc : q₂.IsLocal T₂.tiles :=
      sliceCols_isLocal_of_seam hk_lt le_rfl Sum.inr T₂.tiles hq₂_slice
        (fun r c t hweq => by
          rcases hweq ▸ hqw r c with ⟨_, _, hteq, _⟩ | hsm | ⟨t₂, ht₂, hteq, _⟩
          · exact (tile_map_disjoint (fun _ _ => Sum.inl_ne_inr.symm) (fun hall =>
              window_ne_allBorder_of_isNonempty ⟨hqr, hqc⟩ r c (by
                rw [hweq, hall, Tile.map_allBorder])) hteq).elim
          · exact (colSeam_ne_map_right (fun _ _ => Sum.inl_ne_inr) hsm).elim
          · rwa [tile_map_injective Sum.inr_injective hteq])
        (Or.inr fun r => ⟨Γ₁, Sum.inl, Sum.inr, T₁.tiles, hseam r,
          fun _ _ h => Option.map_injective Sum.inr_injective h⟩)
        (Or.inl rfl)
    refine ⟨q₁.map T₁.proj, ⟨q₁, hq₁_loc, rfl⟩, q₂.map T₂.proj, ⟨q₂, hq₂_loc, rfl⟩, hq₁₂r, ?_⟩
    rw [← hq_eq]
    exact map_colConcat (Sum.elim T₁.proj T₂.proj) (q₁.map Sum.inl) (q₂.map Sum.inr) hq₁₂r
  · rintro ⟨_, ⟨q₁, hq₁w, rfl⟩, _, ⟨q₂, hq₂w, rfl⟩, hrows, rfl⟩
    simp only [map_rows] at hrows
    have hq₁ne : q₁.IsNonempty :=
      (isNonempty_map_iff T₁.proj q₁).1 ((isNonempty_colConcat_iff hrows).1 hp)
    let q : Picture Γ := (q₁.map Sum.inl).colConcat (q₂.map Sum.inr) hrows
    have hq_rows : q.rows = q₁.rows := rfl
    have hq_cols : q.cols = q₁.cols + q₂.cols := rfl
    refine ⟨q, fun r c => ?_,
      map_colConcat (Sum.elim T₁.proj T₂.proj) (q₁.map Sum.inl) (q₂.map Sum.inr) hrows⟩
    by_cases hclt : c.val < q₁.cols
    · exact Or.inl ⟨q₁.window r ⟨c.val, Nat.lt_succ_of_lt hclt⟩, hq₁w _ _,
        (window_colConcat_left (q₁.map Sum.inl) (q₂.map Sum.inr) hrows r
          (c := ⟨c.val, Nat.lt_succ_of_lt hclt⟩) hclt).trans
          (window_map Sum.inl q₁ r ⟨c.val, Nat.lt_succ_of_lt hclt⟩),
        window_right_isSome q₁ r (c := ⟨c.val, Nat.lt_succ_of_lt hclt⟩) hclt⟩
    · by_cases hceq : c.val = q₁.cols
      · refine Or.inr (Or.inl ?_)
        rw [show c = ⟨q₁.cols, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ from Fin.ext hceq,
          window_colConcat_map_seam (Sum.inl : Γ₁ → Γ) (Sum.inr : Γ₂ → Γ) q₁ q₂ hrows r]
        exact colSeam_of_window (Sum.inl : Γ₁ → Γ) (Sum.inr : Γ₂ → Γ)
          hq₁ne hrows r (hq₁w _ _) (hq₂w _ _)
      · have hclt' := c.isLt
        have hcle : c.val - q₁.cols < q₂.cols + 1 := by omega
        exact Or.inr (Or.inr ⟨q₂.window (r.cast (by omega)) ⟨c.val - q₁.cols, hcle⟩, hq₂w _ _,
          (window_colConcat_right_sub (q₁.map Sum.inl) (q₂.map Sum.inr) hrows r
            (c := c) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hclt) (Ne.symm hceq))).trans
            (window_map Sum.inr q₂ (r.cast (by omega)) ⟨c.val - q₁.cols, hcle⟩),
          window_left_isSome q₂ (r.cast (by omega))
            (c := ⟨c.val - q₁.cols, hcle⟩) (Nat.sub_pos_of_lt (by omega))⟩)

/-- Recognizable picture languages are closed under vertical (row) concatenation
`L₁ ⊖ L₂` [GiammarresiRestivo1997]. -/
theorem IsRecognizable.rowConcat {L₁ L₂ : Set (Picture α)}
    (h₁ : IsRecognizable L₁) (h₂ : IsRecognizable L₂) :
    IsRecognizable (rowConcatLang L₁ L₂) := by
  have hEq : rowConcatLang L₁ L₂ =
      Picture.transpose '' colConcatLang (Picture.transpose '' L₁) (Picture.transpose '' L₂) := by
    ext p
    constructor
    · rintro ⟨p₁, hp₁, p₂, hp₂, hcols, rfl⟩
      exact ⟨p₁.transpose.colConcat p₂.transpose hcols,
        ⟨p₁.transpose, ⟨p₁, hp₁, rfl⟩, p₂.transpose, ⟨p₂, hp₂, rfl⟩, hcols, rfl⟩,
        (colConcat_transpose p₁.transpose p₂.transpose hcols).trans
          (rowConcat_congr (transpose_transpose p₁) (transpose_transpose p₂))⟩
    · rintro ⟨_, ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, hrows, rfl⟩, rfl⟩
      exact ⟨p₁, hp₁, p₂, hp₂, hrows,
        (colConcat_transpose p₁.transpose p₂.transpose hrows).trans
          (rowConcat_congr (transpose_transpose p₁) (transpose_transpose p₂))⟩
  rw [hEq]
  exact (h₁.transpose.colConcat h₂.transpose).transpose

/-- Every singleton language `{p}` is recognizable (for both nonempty pictures and `empty α`). -/
theorem IsRecognizable.singleton (p : Picture α) : IsRecognizable ({p} : Set (Picture α)) := by
  have hsingle (a : α) : IsRecognizable ({single a} : Set (Picture α)) := by
    let Θ : Set (Tile Unit) :=
      {t | ¬ (t.topRight.isSome ∧ t.bottomRight.isSome) ∧
        ¬ (t.bottomLeft.isSome ∧ t.bottomRight.isSome)}
    refine IsRecognizable.of_tilingOnNonempty Θ (fun _ : Unit => a) fun x hx => ?_
    constructor
    · rintro ⟨q, hqw, rfl⟩
      have hq : q.IsNonempty := hx
      exact Picture.ext ((rows_eq_one_iff_not_vert_isSome hq).2 fun r c => (hqw r c).1)
        ((cols_eq_one_iff_not_horiz_isSome hq).2 fun r c => (hqw r c).2) fun _ _ => rfl
    · rintro rfl
      exact ⟨single (), fun r c =>
        ⟨(rows_eq_one_iff_not_vert_isSome (isNonempty_single ())).1 rfl r c,
         (cols_eq_one_iff_not_horiz_isSome (isNonempty_single ())).1 rfl r c⟩, rfl⟩
  have hcol_sing {p₁ p₂ : Picture α}
      (h₁ : IsRecognizable ({p₁} : Set (Picture α)))
      (h₂ : IsRecognizable ({p₂} : Set (Picture α))) (h : p₁.rows = p₂.rows) :
      IsRecognizable ({p₁.colConcat p₂ h} : Set (Picture α)) := by
    have hEq : colConcatLang ({p₁} : Set (Picture α)) {p₂} = {p₁.colConcat p₂ h} :=
      Set.ext fun _ => ⟨fun ⟨_, h1, _, h2, _, hx⟩ => h1 ▸ h2 ▸ hx,
        fun hx => ⟨p₁, rfl, p₂, rfl, h, hx⟩⟩
    exact hEq ▸ h₁.colConcat h₂
  have hcol_ind (P : Picture α → Prop)
      (hslice : ∀ q a b (hab : a < b) (hb : b ≤ q.cols),
        P q → P (sliceCols q a b hab hb))
      (hbase : ∀ q, q.IsNonempty → q.cols = 1 → P q → IsRecognizable ({q} : Set (Picture α))) :
      ∀ (k : ℕ) (q : Picture α), q.IsNonempty → q.cols = k + 1 → P q →
        IsRecognizable ({q} : Set (Picture α)) := fun k => by
    induction k with
    | zero => exact fun q hq hc hP => hbase q hq hc hP
    | succ k ih =>
      intro q hq hc hP
      let l := sliceCols q 0 1 Nat.zero_lt_one (by grind)
      let r := sliceCols q 1 q.cols (by grind) le_rfl
      exact (colConcat_sliceCols_split q Nat.zero_lt_one (by grind)) ▸ hcol_sing
        (hbase l (isNonempty_sliceCols ..) rfl (hslice q 0 1 _ _ hP))
        (ih r (isNonempty_sliceCols ..) (by grind) (hslice q 1 q.cols _ _ hP))
        (rfl : l.rows = r.rows)
  have hrow1 (q : Picture α) (hq : q.IsNonempty) (hqr : q.rows = 1) :
      IsRecognizable ({q} : Set (Picture α)) :=
    hcol_ind (fun x => x.rows = 1) (fun _ _ _ _ _ h => h)
      (fun x _ hxc hxr =>
        (Picture.ext hxr hxc fun r c =>
          congrArg₂ x.entry (Fin.ext (by omega)) (Fin.ext (by omega)) :
            x = single (x.entry ⟨0, by omega⟩ ⟨0, by omega⟩)) ▸ hsingle _)
      (q.cols - 1) q hq (by grind) hqr
  by_cases hp : p.IsNonempty
  · refine hcol_ind (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q hq hqc _ => ?_)
      (p.cols - 1) p hp (by grind) trivial
    have htr : Picture.transpose '' ({q.transpose} : Set (Picture α)) = {q} := by simp
    exact htr ▸ (hrow1 q.transpose ((isNonempty_transpose q).2 hq) hqc).transpose
  · obtain rfl := not_isNonempty_iff_eq_empty.1 hp
    exact isRecognizable_empty.of_eq_on_isNonempty fun x hx => by
      simp [show x ≠ empty α from fun h => not_isNonempty_empty (h ▸ hx)]

/-- Every finite picture language is recognizable. -/
theorem IsRecognizable.of_finite {L : Set (Picture α)} (hfin : L.Finite) :
    IsRecognizable L := by
  have : Finite L := hfin.to_subtype
  have hEq : L = ⋃ p : L, ({p.val} : Set (Picture α)) := by ext x; simp
  rw [hEq]
  exact IsRecognizable.iUnion fun p => IsRecognizable.singleton p.val

/-! ### Closure of `REC` under positive horizontal and vertical closure -/

private theorem bool_tag_disjoint {γ : Type*} (b : Bool) (x y : γ) : (b, x) ≠ (!b, y) := by
  intro h; have := congrArg Prod.fst h; cases b <;> cases this

private theorem option_map_snd_cancel {γ : Type*} {b₁ b₂ : Bool} (o₁ o₂ : Option γ)
    (h : o₁.map (b₁, ·) = o₂.map (b₂, ·)) : o₁ = o₂ := by
  have h' := congrArg (Option.map Prod.snd) h
  simpa only [Option.map_map, Function.comp_def, Option.map_id'] using h'

/-- Recognizable picture languages are closed under positive horizontal (column) closure
`L⊘⁺` [GiammarresiRestivo1997]. -/
theorem IsRecognizable.colPlus {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (colPlus L) := by
  rcases hL with ⟨Γ₀, T, rfl⟩
  have := T.finite
  let Γ := Bool × Γ₀
  let SameBlock (t : Tile Γ) : Prop := ∃ b : Bool, ∃ t₀ ∈ T.tiles, t = t₀.map (b, ·)
  let SwitchSeam (t : Tile Γ) : Prop := ∃ b : Bool, ColSeam (b, ·) (!b, ·) T.tiles T.tiles t
  let Θ : Set (Tile Γ) := {t | SameBlock t ∨ SwitchSeam t}
  have hsame_mem {b₁ b₂ : Bool} {t₁ t₂ : Tile Γ₀} (ht₂ : t₂ ∈ T.tiles)
      (h : t₁.map (b₁, ·) = t₂.map (b₂, ·)) : t₁ ∈ T.tiles := by
    have h1 : t₁ = t₂ := by
      simpa [Tile.map_comp, Tile.map_id] using congrArg (Tile.map Prod.snd) h
    rwa [h1]
  have hnot_switch_map {b₀ : Bool} {t₀ : Tile Γ₀} : ¬ SwitchSeam (t₀.map (b₀, ·)) := by
    rintro ⟨b, hsm⟩
    cases b <;> cases b₀
    · exact colSeam_ne_map_left (bool_tag_disjoint false) hsm
    · exact colSeam_ne_map_right (bool_tag_disjoint false) hsm
    · exact colSeam_ne_map_right (bool_tag_disjoint true) hsm
    · exact colSeam_ne_map_left (bool_tag_disjoint true) hsm
  refine IsRecognizable.of_tilingOnNonempty Θ (fun x => T.proj x.2) fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    have hcol_const := col_tag_const hqr Prod.fst fun r c _ _ htr hbr => by
      rcases hqw r c with ⟨b, _, _, ht⟩ | ⟨b, _, _, _, _, ht, _, _, _, _, _⟩
      · exact tag_eq_of_option_map_pair (b, ·) Prod.fst (fun _ => rfl)
          ((congrArg Tile.topRight ht).symm.trans htr)
          ((congrArg Tile.bottomRight ht).symm.trans hbr)
      · exact tag_eq_of_option_map_pair (!b, ·) Prod.fst (fun _ => rfl)
          ((congrArg Tile.topRight ht).symm.trans htr)
          ((congrArg Tile.bottomRight ht).symm.trans hbr)
    let colTag (c : Fin q.cols) : Bool := (q.entry ⟨0, hqr⟩ c).1
    have hseam_at {c : ℕ} (hc1 : 0 < c) (hc2 : c < q.cols)
        (hflip : colTag ⟨c - 1, by omega⟩ = !colTag ⟨c, hc2⟩) (r : Fin (q.rows + 1)) :
        SwitchSeam (q.window r ⟨c, by omega⟩) := by
      rcases hqw r ⟨c, by omega⟩ with ⟨b, t₀, _, ht⟩ | hsm
      · exfalso
        have hsame_row (i : Fin q.rows) {o₁ o₂ : Option Γ₀}
            (h1 : o₁.map (b, ·) = some (q.entry i ⟨c - 1, by omega⟩))
            (h2 : o₂.map (b, ·) = some (q.entry i ⟨c, hc2⟩)) : False :=
          Bool.eq_not_iff.1 hflip <| (hcol_const i ⟨c - 1, by omega⟩).symm.trans <|
            (tag_eq_of_option_map_pair (b, ·) Prod.fst (fun _ => rfl) h1 h2).trans
              (hcol_const i ⟨c, hc2⟩)
        have hcell (i : Fin q.rows) (r' : Fin (q.rows + 2)) (hr' : r'.val = i.val + 1) :
            q.bordered r' ⟨c, by omega⟩ = some (q.entry i ⟨c - 1, by omega⟩) ∧
            q.bordered r' ⟨c + 1, by omega⟩ = some (q.entry i ⟨c, hc2⟩) :=
          ⟨bordered_at hr' (Nat.sub_add_cancel hc1).symm, bordered_at hr' rfl⟩
        by_cases hr0 : r.val = 0
        · obtain ⟨h1, h2⟩ := hcell ⟨0, hqr⟩ ⟨r.val + 1, by omega⟩ (congrArg (· + 1) hr0)
          exact hsame_row ⟨0, hqr⟩ ((congrArg Tile.bottomLeft ht).symm.trans h1)
            ((congrArg Tile.bottomRight ht).symm.trans h2)
        · obtain ⟨h1, h2⟩ := hcell ⟨r.val - 1, by omega⟩ ⟨r.val, by omega⟩
            (Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)).symm
          exact hsame_row ⟨r.val - 1, by omega⟩ ((congrArg Tile.topLeft ht).symm.trans h1)
            ((congrArg Tile.topRight ht).symm.trans h2)
      · exact hsm
    have hblock : ∀ a b (hab : a < b) (hb : b ≤ q.cols),
        (∀ c : Fin (b - a), colTag ⟨a + c.val, by omega⟩ = colTag ⟨a, by omega⟩) →
        (a = 0 ∨ ∃ ha_pos : 0 < a, colTag ⟨a - 1, by omega⟩ = !colTag ⟨a, by omega⟩) →
        (b = q.cols ∨ ∃ hb_lt : b < q.cols, colTag ⟨b - 1, by omega⟩ = !colTag ⟨b, hb_lt⟩) →
        (sliceCols q a b hab hb).map (fun x => T.proj x.2) ∈ T.language := by
      intro a b hab hb hsame hleft hright
      let b₀ := colTag ⟨a, by omega⟩
      let q_sub : Picture Γ₀ := (sliceCols q a b hab hb).map Prod.snd
      have hsub_eq : q_sub.map (b₀, ·) = sliceCols q a b hab hb :=
        ext_nat rfl rfl fun r c hr hc => by
          dsimp only [Picture.map, q_sub, sliceCols] at hr hc ⊢
          exact Prod.ext ((hcol_const ⟨r, hr⟩ ⟨a + c, by omega⟩).trans (hsame ⟨c, hc⟩)).symm rfl
      refine ⟨q_sub, sliceCols_isLocal_of_seam hab hb (b₀, ·) T.tiles hsub_eq
        (fun r c t hweq => by
          rcases hweq ▸ hqw r c with ⟨_, _, ht₀, hteq⟩ | hsm
          · exact hsame_mem ht₀ hteq
          · exact (hnot_switch_map hsm).elim)
        (hleft.imp id fun ⟨ha_pos, haseam⟩ r => by
          obtain ⟨b', hsm⟩ := hseam_at ha_pos (by omega) haseam r
          exact ⟨Γ₀, (b', ·), (!b', ·), T.tiles, hsm, option_map_snd_cancel⟩)
        (hright.imp id fun ⟨hb_lt, hbseam⟩ r => by
          obtain ⟨b', hsm⟩ := hseam_at (by omega) hb_lt hbseam r
          exact ⟨Γ₀, (b', ·), (!b', ·), T.tiles, hsm, option_map_snd_cancel⟩), rfl⟩
    have hrun : ∀ m a (ha : a < q.cols), q.cols - a ≤ m →
        (a = 0 ∨ ∃ ha_pos : 0 < a, colTag ⟨a - 1, by omega⟩ = !colTag ⟨a, ha⟩) →
        ColPlus T.language ((sliceCols q a q.cols ha le_rfl).map (fun x => T.proj x.2)) :=
      fun m => by
      induction m with
      | zero => exact fun a ha hm => by omega
      | succ m ih =>
        intro a ha hm hleft
        by_cases hall : ∀ c : Fin (q.cols - a), colTag ⟨a + c.val, by omega⟩ = colTag ⟨a, ha⟩
        · exact ColPlus.single (hblock a q.cols ha le_rfl hall hleft (Or.inl rfl))
        · push Not at hall
          have hex : ∃ d, ∃ hd : a + d < q.cols, colTag ⟨a + d, hd⟩ ≠ colTag ⟨a, ha⟩ :=
            let ⟨c, hc⟩ := hall; ⟨c.val, by omega, hc⟩
          classical
          let d := Nat.find hex
          obtain ⟨hd_lt, hd_ne⟩ := Nat.find_spec hex
          have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 =>
            hd_ne (congrArg colTag (Fin.ext (by simp [d, hd0])))
          have hsame : ∀ c : Fin (a + d - a), colTag ⟨a + c.val, by omega⟩ = colTag ⟨a, ha⟩ :=
            fun c => by_contra fun hne =>
              Nat.find_min hex (by omega : c.val < d) ⟨by omega, hne⟩
          have hflip : colTag ⟨a + d - 1, by omega⟩ = !colTag ⟨a + d, hd_lt⟩ := by
            have hprev : colTag ⟨a + d - 1, by omega⟩ = colTag ⟨a, ha⟩ := by
              simpa [Nat.add_sub_assoc hd_pos] using hsame ⟨d - 1, by omega⟩
            exact hprev.trans (Bool.eq_not_iff.2 hd_ne.symm)
          have hcat := (map_colConcat (fun x : Γ => T.proj x.2)
            (sliceCols q a (a + d) (by omega) (by omega))
            (sliceCols q (a + d) q.cols hd_lt le_rfl) rfl).symm.trans
            (congrArg (Picture.map (fun x : Γ => T.proj x.2))
              (colConcat_sliceCols q (by omega) hd_lt le_rfl))
          rw [← hcat]
          exact ColPlus.cons
            (hblock a (a + d) (by omega) (by omega) hsame hleft (Or.inr ⟨hd_lt, hflip⟩))
            (ih (a + d) hd_lt (by omega) (Or.inr ⟨by omega, hflip⟩)) rfl
    simpa [Picture.colPlus, sliceCols_zero_cols q ⟨hqr, hqc⟩] using
      hrun q.cols 0 hqc le_rfl (Or.inl rfl)
  · intro hmem
    have hbuild : ∀ x, ColPlus T.language x → x.IsNonempty → ∀ b₀ : Bool,
        ∃ (q : Picture Γ) (hqne : q.IsNonempty), q.IsLocal Θ ∧
          q.map (fun z => T.proj z.2) = x ∧
          (∀ r : Fin q.rows, (q.entry r ⟨0, hqne.2⟩).1 = b₀) ∧
          (∀ r : Fin (q.rows + 1), (q.map Prod.snd).window r ⟨0, by omega⟩ ∈ T.tiles) := by
      intro x hx
      induction hx with
      | single hp' =>
        intro hxne b₀
        rcases hp' with ⟨q₀, hq₀w, rfl⟩
        exact ⟨q₀.map (b₀, ·), hxne,
          fun r c => Or.inl ⟨b₀, q₀.window r c, hq₀w r c, window_map _ _ _ _⟩,
          rfl, fun _ => rfl, fun r => hq₀w r ⟨0, by omega⟩⟩
      | @cons p₁ p₂ hp₁ _ hrows ih =>
        intro hxne b₀
        have hp₁ne : p₁.IsNonempty := (isNonempty_colConcat_iff hrows).1 hxne
        have hp₂ne : p₂.IsNonempty :=
          ⟨hrows ▸ hp₁ne.1,
            Nat.pos_of_ne_zero fun h0 => Nat.ne_of_gt (hrows ▸ hp₁ne.1) (p₂.empty_iff.2 h0)⟩
        rcases hp₁ with ⟨q₁, hq₁w, rfl⟩
        have hq₁ne : q₁.IsNonempty := hp₁ne
        obtain ⟨q₂, hq₂ne, hq₂w, hq₂p, hq₂col0, hq₂left⟩ := ih hp₂ne (!b₀)
        have hrows' : q₁.rows = q₂.rows := hrows.trans (congrArg Picture.rows hq₂p).symm
        let q : Picture Γ := (q₁.map (b₀, ·)).colConcat q₂ hrows'
        let q₂' : Picture Γ₀ := q₂.map Prod.snd
        have hq₂_col1 (i : Fin (q₂.rows + 2)) :
            q₂.bordered i ⟨1, by omega⟩ = (q₂'.bordered i ⟨1, by omega⟩).map (!b₀, ·) := by
          by_cases hr : 0 < i.val ∧ i.val ≤ q₂.rows
          · rw [bordered_of_mem q₂ (c := ⟨1, by omega⟩) hr.1 hr.2 Nat.zero_lt_one hq₂ne.2,
              bordered_of_mem q₂' (c := ⟨1, by omega⟩) hr.1 hr.2 Nat.zero_lt_one hq₂ne.2]
            exact congrArg some (Prod.ext (hq₂col0 _) rfl)
          · exact (bordered_eq_none_iff (p := q₂) |>.2 (fun h => hr ⟨h.1, h.2.1⟩)).trans
              (congrArg (Option.map (!b₀, ·))
                (bordered_eq_none_iff (p := q₂') |>.2 (fun h => hr ⟨h.1, h.2.1⟩))).symm
        refine ⟨q, (isNonempty_colConcat_iff hrows').2 hq₁ne, fun r c => ?_,
          (map_colConcat (fun z => T.proj z.2) (q₁.map (b₀, ·)) q₂ hrows').trans
            (colConcat_congr rfl hq₂p),
          fun r => by
            change (if hc : 0 < q₁.cols then (b₀, q₁.entry r ⟨0, hc⟩) else _).1 = b₀
            simp [hq₁ne.2],
          fun r => (window_eq_of_eq (map_colConcat Prod.snd (q₁.map (b₀, ·)) q₂ hrows') r
              ⟨0, by omega⟩).symm ▸
            (window_colConcat_left q₁ q₂' hrows' r (c := ⟨0, by omega⟩) hq₁ne.2).symm ▸
              hq₁w r ⟨0, by omega⟩⟩
        by_cases hclt : c.val < q₁.cols
        · exact Or.inl ⟨b₀, q₁.window r ⟨c.val, Nat.lt_succ_of_lt hclt⟩, hq₁w _ _,
            (window_colConcat_left (q₁.map (b₀, ·)) q₂ hrows' r
              (c := ⟨c.val, Nat.lt_succ_of_lt hclt⟩) hclt).trans
              (window_map (b₀, ·) q₁ r ⟨c.val, Nat.lt_succ_of_lt hclt⟩)⟩
        · by_cases hceq : c.val = q₁.cols
          · refine Or.inr ⟨b₀, ?_⟩
            rw [show c = ⟨(q₁.map (b₀, ·)).cols, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ from
                Fin.ext hceq,
              window_colConcat_seam (q₁.map (b₀, ·)) q₂ hrows' r]
            have hq₁m := window_map (b₀, ·) q₁ r ⟨q₁.cols, by omega⟩
            refine Eq.subst (motive := ColSeam (b₀, ·) (!b₀, ·) T.tiles T.tiles) ?_
              (colSeam_of_window (b₀, ·) (!b₀, ·) hq₁ne hrows' r (hq₁w _ _) (hq₂left _))
            exact Tile.ext (congrArg Tile.topLeft hq₁m).symm (hq₂_col1 _).symm
              (congrArg Tile.bottomLeft hq₁m).symm
              (hq₂_col1 ⟨r.val + 1, Nat.succ_lt_succ (hrows' ▸ r.isLt)⟩).symm
          · exact (window_colConcat_right_sub (q₁.map (b₀, ·)) q₂ hrows' r (c := c)
              (Nat.lt_of_le_of_ne (Nat.not_lt.1 hclt) (Ne.symm hceq))).symm ▸ hq₂w _ _
    obtain ⟨q, _, hq, hqmap, _, _⟩ := hbuild p hmem hp false
    exact ⟨q, hq, hqmap⟩

/-- Recognizable picture languages are closed under positive vertical (row) closure
`L⊖⁺` [GiammarresiRestivo1997]. -/
theorem IsRecognizable.rowPlus {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.rowPlus L) := by
  have hmem : ∀ p, RowPlus L p ↔ ColPlus (Picture.transpose '' L) p.transpose := fun p => by
    constructor
    · intro hp
      induction hp with
      | single h => exact ColPlus.single ⟨_, h, rfl⟩
      | @cons p₁ q₁ hp _ hcols ih =>
        rw [rowConcat_transpose]
        exact ColPlus.cons (Set.mem_image_of_mem Picture.transpose hp) ih hcols
    · intro hp
      have h : ∀ q, ColPlus (Picture.transpose '' L) q → RowPlus L q.transpose := fun q hq => by
        induction hq with
        | single h =>
          rcases h with ⟨x, hx, rfl⟩
          exact RowPlus.single hx
        | cons h _ hrows ih =>
          rcases h with ⟨x, hx, rfl⟩
          rw [colConcat_transpose]
          exact rowConcat_congr (transpose_transpose x) rfl ▸ RowPlus.cons hx ih hrows
      exact h p.transpose hp
  have hEq : Picture.rowPlus L = Picture.transpose '' Picture.colPlus (Picture.transpose '' L) :=
    Set.ext fun p => ⟨fun hp => ⟨p.transpose, (hmem p).1 hp, rfl⟩,
      fun ⟨q, hq, hqp⟩ => hqp ▸ (hmem q.transpose).2 hq⟩
  rw [hEq]
  exact hL.transpose.colPlus.transpose

end Cslib.Picture

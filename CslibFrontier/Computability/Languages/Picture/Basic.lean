/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WangTile.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option

/-!
# Finite rectangular pictures, local picture languages, and tiling systems

This module defines finite rectangular pictures over an alphabet `Σ` together with the bordered
`2 × 2` window constraints, local picture languages (`LOC`), and tiling systems (`REC`) of
[GiammarresiRestivo1997, §2, §§7.1–7.2].

A picture `p : Picture Σ` is either a positive `p.rows × p.cols` rectangular array of symbols from
`Σ` (`Σ^{++}`) or the unique `0 × 0` empty picture `Λ` (`Picture.empty Σ`), enforced by
`empty_iff : rows = 0 ↔ cols = 0`, giving the chapter's exact domain `Σ^{**} = Σ^{++} ∪ {Λ}`
[GiammarresiRestivo1997, §2]. Surrounding `p` with a distinguished border symbol `#` (modeled
canonically as `none : Option Σ`) yields the bordered picture `p.bordered` of size
`(p.rows + 2) × (p.cols + 2)`. Its `2 × 2` sub-blocks (`p.window r c : Picture.Tile Σ`) form the
tile set `p.tileSet` (Giammarresi and Restivo's `B_{2,2}(p̂)`).

**The empty picture.** A picture is nonempty (`p.IsNonempty`) when `0 < p.rows ∧ 0 < p.cols`, and
`¬ p.IsNonempty ↔ p = Picture.empty Σ` (`Picture.not_isNonempty_iff_eq_empty`). For
`Picture.empty Σ`, every entry of `bordered` is `none`, so its tile set is `{Tile.allBorder}`;
conversely, `Tile.allBorder` never occurs in `p.tileSet` for a nonempty picture
(`Picture.allBorder_mem_tileSet_iff`). Thus `localLanguage {Tile.allBorder} = {Picture.empty Σ}`
(`Picture.localLanguage_singleton_allBorder`), and adding or removing `Tile.allBorder` toggles
membership of `Picture.empty Σ` independently of all nonempty pictures
(`IsRecognizable.of_eq_on_isNonempty`).

**Comparison with `Cslib.WangTile`.** `Cslib.WangTile.Rectangle τ w h` encodes an unbordered
finite rectangular tiling of `ℕ`-colored Wang tiles with southwest origin and pairwise edge-color
matching (supporting infinite-plane tiling undecidability in `Computability/WangTile`), whereas
`Picture.TilingSystem` operates on arbitrary finite alphabets with `#`-bordered `2 × 2` windows and
letter-to-letter projections. For any valid picture dimensions (`w = 0 ↔ h = 0`),
`WangTile.rectangleEquivLocalPicture` exhibits every `WangTile.Rectangle τ w h` as a local
`Picture WangTile` under `WangTile.localTiles τ`.

## Main definitions

* `Cslib.Picture`, `Cslib.Picture.empty`, `Cslib.Picture.IsNonempty`, `Cslib.Picture.map`:
  finite rectangular pictures over `Σ^{**} = Σ^{++} ∪ {Λ}` and letter-to-letter projections.
* `Cslib.Picture.Tile`, `Cslib.Picture.Tile.allBorder`: `2 × 2` bordered tiles over `Option Γ`.
* `Cslib.Picture.bordered`, `Cslib.Picture.window`, `Cslib.Picture.tileSet`: the bordered picture
  `p̂` and its `2 × 2` windows `B_{2,2}(p̂)`.
* `Cslib.Picture.IsLocal`, `Cslib.Picture.localLanguage`, `Cslib.Picture.IsLocalLanguage`: local
  picture languages (`LOC`).
* `Cslib.Picture.TilingSystem`, `Cslib.Picture.TilingSystem.language`,
  `Cslib.Picture.IsRecognizable`: tiling systems and tiling-recognizable picture languages (`REC`).
* `Cslib.WangTile.localTiles`, `Cslib.WangTile.rectangleEquivLocalPicture`: embedding of finite
  Wang-tile rectangles into local picture languages.

## Main results

* `Cslib.Picture.not_isNonempty_iff_eq_empty`: `¬ p.IsNonempty ↔ p = Picture.empty α`.
* `Cslib.Picture.allBorder_mem_tileSet_iff`, `Cslib.Picture.localLanguage_singleton_allBorder`:
  `Tile.allBorder` characterizes the unique empty picture `Picture.empty α`.
* `Cslib.Picture.IsRecognizable.of_local`, `Cslib.Picture.IsRecognizable.map`,
  `Cslib.Picture.IsRecognizable.of_eq_on_isNonempty`: local languages are recognizable, `REC` is
  closed under letter-to-letter projection, and empty-picture acceptance can be adjusted freely.
* `Cslib.WangTile.rectangleEquivLocalPicture`: bijection between `WangTile.Rectangle τ w h` and
  `h × w` pictures local for `WangTile.localTiles τ` whenever `w = 0 ↔ h = 0`.

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997], §2,
  §§7.1–7.2
-/

public section

universe u v w

namespace Cslib

/-- A finite rectangular picture over an alphabet `Σ`: either a positive `rows × cols` array of
symbols from `Σ` (`Σ^{++}`) or the unique `0 × 0` empty picture `Λ` (`empty_iff : rows = 0 ↔
cols = 0`), matching the domain `Σ^{**} = Σ^{++} ∪ {Λ}` of [GiammarresiRestivo1997, §2]. -/
structure Picture (α : Type u) where
  /-- Number of rows (height). -/
  rows : ℕ
  /-- Number of columns (width). -/
  cols : ℕ
  /-- Either both dimensions are zero (the unique empty picture `Λ`) or both are positive. -/
  empty_iff : rows = 0 ↔ cols = 0
  /-- Symbol at row `r` (increasing downward) and column `c` (increasing rightward). -/
  entry : Fin rows → Fin cols → α

namespace Picture

variable {α : Type u} {Γ : Type v} {Δ : Type w}

/-- Two pictures with equal dimensions and equal corresponding entries are equal. -/
theorem ext {p q : Picture α} (hrows : p.rows = q.rows) (hcols : p.cols = q.cols)
    (hentry : ∀ (r : Fin p.rows) (c : Fin p.cols),
      p.entry r c = q.entry (Fin.cast hrows r) (Fin.cast hcols c)) : p = q := by
  cases p with
  | mk r₁ c₁ h₁ e₁ =>
    cases q with
    | mk r₂ c₂ h₂ e₂ =>
      dsimp only at hrows hcols hentry
      subst hrows hcols
      congr
      funext r c
      exact hentry r c

/-- The unique empty `0 × 0` picture `Λ`. -/
@[expose] def empty (α : Type u) : Picture α where
  rows := 0
  cols := 0
  empty_iff := Iff.rfl
  entry r := Fin.elim0 r

/-- The empty picture has `0` rows. -/
@[scoped grind =] theorem empty_rows : (empty α).rows = 0 := rfl

/-- The empty picture has `0` columns. -/
@[scoped grind =] theorem empty_cols : (empty α).cols = 0 := rfl

scoped grind_pattern empty_iff => self.rows
scoped grind_pattern empty_iff => self.cols

/-- A picture is **nonempty** when both dimensions are positive (the class `Σ^{++}` of
[GiammarresiRestivo1997, §2]). -/
@[expose] def IsNonempty (p : Picture α) : Prop :=
  0 < p.rows ∧ 0 < p.cols

/-- Unfolding lemma for `Picture.IsNonempty` scoped to `grind`. -/
@[scoped grind =] theorem isNonempty_iff (p : Picture α) :
    p.IsNonempty ↔ 0 < p.rows ∧ 0 < p.cols := Iff.rfl

@[simp] theorem not_isNonempty_empty : ¬ (empty α).IsNonempty := by
  grind

/-- A picture fails to be nonempty if and only if it is the unique `0 × 0` empty picture `Λ`. -/
theorem not_isNonempty_iff_eq_empty {p : Picture α} : ¬ p.IsNonempty ↔ p = empty α := by
  constructor
  · intro hp
    exact Picture.ext (by grind) (by grind) fun r => Fin.elim0 (Fin.cast (by grind) r)
  · rintro rfl
    exact not_isNonempty_empty

/-- Apply a letter-to-letter projection `f : Σ → Γ` entrywise to a picture. -/
@[expose] def map (f : α → Γ) (p : Picture α) : Picture Γ where
  rows := p.rows
  cols := p.cols
  empty_iff := p.empty_iff
  entry r c := f (p.entry r c)

@[simp, scoped grind =] theorem map_rows (f : α → Γ) (p : Picture α) : (p.map f).rows = p.rows :=
  rfl

@[simp, scoped grind =] theorem map_cols (f : α → Γ) (p : Picture α) : (p.map f).cols = p.cols :=
  rfl

@[simp, scoped grind =] theorem map_entry (f : α → Γ) (p : Picture α) (r : Fin p.rows)
    (c : Fin p.cols) : (p.map f).entry r c = f (p.entry r c) := rfl

@[simp, scoped grind =] theorem map_id (p : Picture α) : p.map id = p := rfl

theorem map_comp (g : Γ → Δ) (f : α → Γ) (p : Picture α) :
    (p.map f).map g = p.map (g ∘ f) := rfl

@[simp, scoped grind =] theorem map_empty (f : α → Γ) : (empty α).map f = empty Γ :=
  Picture.ext rfl rfl fun r => Fin.elim0 r

@[simp, scoped grind =] theorem isNonempty_map_iff (f : α → Γ) (p : Picture α) :
    (p.map f).IsNonempty ↔ p.IsNonempty := Iff.rfl

/-! ### Bordered `2 × 2` tiles -/

/-- A `2 × 2` tile over `Γ ∪ {#}`, where `none` represents the border symbol `#` and `some a`
represents a letter `a : Γ` [GiammarresiRestivo1997, §7.1]. -/
structure Tile (Γ : Type v) where
  /-- Top-left entry of the `2 × 2` window. -/
  topLeft : Option Γ
  /-- Top-right entry of the `2 × 2` window. -/
  topRight : Option Γ
  /-- Bottom-left entry of the `2 × 2` window. -/
  bottomLeft : Option Γ
  /-- Bottom-right entry of the `2 × 2` window. -/
  bottomRight : Option Γ
  deriving DecidableEq

namespace Tile

/-- Two tiles with equal entries at all four corners are equal. -/
@[ext] theorem ext {t₁ t₂ : Tile Γ}
    (htl : t₁.topLeft = t₂.topLeft) (htr : t₁.topRight = t₂.topRight)
    (hbl : t₁.bottomLeft = t₂.bottomLeft) (hbr : t₁.bottomRight = t₂.bottomRight) :
    t₁ = t₂ := by
  cases t₁; cases t₂; simp only [mk.injEq]; exact ⟨htl, htr, hbl, hbr⟩

/-- The all-border `2 × 2` tile whose four entries are all `# = none`. -/
@[expose] def allBorder : Tile Γ := ⟨none, none, none, none⟩

/-- Apply a letter map `f : Γ → Σ` to the non-border entries of a tile. -/
@[expose] def map (f : Γ → α) (t : Tile Γ) : Tile α where
  topLeft := t.topLeft.map f
  topRight := t.topRight.map f
  bottomLeft := t.bottomLeft.map f
  bottomRight := t.bottomRight.map f

/-- Top-left entry of `Tile.allBorder`. -/
@[simp] theorem allBorder_topLeft :
    (allBorder : Tile Γ).topLeft = none := rfl

/-- Top-right entry of `Tile.allBorder`. -/
@[simp] theorem allBorder_topRight :
    (allBorder : Tile Γ).topRight = none := rfl

/-- Bottom-left entry of `Tile.allBorder`. -/
@[simp] theorem allBorder_bottomLeft :
    (allBorder : Tile Γ).bottomLeft = none := rfl

/-- Bottom-right entry of `Tile.allBorder`. -/
@[simp] theorem allBorder_bottomRight :
    (allBorder : Tile Γ).bottomRight = none := rfl

/-- Top-left entry of `t.map f`. -/
@[simp] theorem map_topLeft (f : Γ → α) (t : Tile Γ) :
    (t.map f).topLeft = t.topLeft.map f := rfl

/-- Top-right entry of `t.map f`. -/
@[simp] theorem map_topRight (f : Γ → α) (t : Tile Γ) :
    (t.map f).topRight = t.topRight.map f := rfl

/-- Bottom-left entry of `t.map f`. -/
@[simp] theorem map_bottomLeft (f : Γ → α) (t : Tile Γ) :
    (t.map f).bottomLeft = t.bottomLeft.map f := rfl

/-- Bottom-right entry of `t.map f`. -/
@[simp] theorem map_bottomRight (f : Γ → α) (t : Tile Γ) :
    (t.map f).bottomRight = t.bottomRight.map f := rfl

@[simp] theorem map_allBorder (f : Γ → α) :
    (allBorder : Tile Γ).map f = allBorder := rfl

@[simp] theorem map_id (t : Tile Γ) : t.map id = t := by
  ext1 <;> simp

theorem map_comp (g : α → Δ) (f : Γ → α) (t : Tile Γ) :
    (t.map f).map g = t.map (g ∘ f) := by
  ext1 <;> simp [Option.map_map]

/-- Equivalence coding a tile as its four entries `(topLeft, topRight, bottomLeft, bottomRight)`. -/
private def equivProd : Tile Γ ≃ Option Γ × Option Γ × Option Γ × Option Γ where
  toFun t := (t.topLeft, t.topRight, t.bottomLeft, t.bottomRight)
  invFun
    | (tl, tr, bl, br) => ⟨tl, tr, bl, br⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite Γ] : Finite (Tile Γ) :=
  Finite.of_equiv _ equivProd.symm

end Tile

attribute [scoped grind =]
  Tile.allBorder_topLeft Tile.allBorder_topRight Tile.allBorder_bottomLeft
  Tile.allBorder_bottomRight Tile.map_topLeft Tile.map_topRight Tile.map_bottomLeft
  Tile.map_bottomRight Tile.map_allBorder Tile.map_id

/-! ### Bordered pictures and `2 × 2` windows -/

/-- The bordered picture `p̂` of size `(p.rows + 2) × (p.cols + 2)` over `Option Σ`, surrounding
`p` with a one-cell frame of the border symbol `# = none` [GiammarresiRestivo1997, §2]. -/
@[expose] def bordered (p : Picture α) (r : Fin (p.rows + 2)) (c : Fin (p.cols + 2)) :
    Option α :=
  if hr1 : 0 < r.val then
    if hr2 : r.val ≤ p.rows then
      if hc1 : 0 < c.val then
        if hc2 : c.val ≤ p.cols then
          some (p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩)
        else none
      else none
    else none
  else none

@[simp, scoped grind =] theorem bordered_top (p : Picture α) (c : Fin (p.cols + 2)) :
    p.bordered 0 c = none := by
  simp [bordered]

@[simp, scoped grind =] theorem bordered_bottom (p : Picture α) (c : Fin (p.cols + 2)) :
    p.bordered ⟨p.rows + 1, by omega⟩ c = none := by
  simp [bordered]

@[simp, scoped grind =] theorem bordered_left (p : Picture α) (r : Fin (p.rows + 2)) :
    p.bordered r 0 = none := by
  simp [bordered]

@[simp, scoped grind =] theorem bordered_right (p : Picture α) (r : Fin (p.rows + 2)) :
    p.bordered r ⟨p.cols + 1, by omega⟩ = none := by
  simp [bordered]

/-- Interior value of `p.bordered` given bounds `0 < r ≤ p.rows` and `0 < c ≤ p.cols`. -/
@[scoped grind =] theorem bordered_of_mem (p : Picture α) {r : Fin (p.rows + 2)}
    {c : Fin (p.cols + 2)} (hr1 : 0 < r.val) (hr2 : r.val ≤ p.rows) (hc1 : 0 < c.val)
    (hc2 : c.val ≤ p.cols) :
    p.bordered r c = some (p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩) := by
  simp [bordered, hr1, hr2, hc1, hc2]

@[simp, scoped grind =] theorem bordered_interior (p : Picture α) (r : Fin p.rows)
    (c : Fin p.cols) :
    p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ = some (p.entry r c) := by
  grind

theorem bordered_at {p : Picture α} {r' : Fin (p.rows + 2)} {c' : Fin (p.cols + 2)}
    {r : Fin p.rows} {c : Fin p.cols} (hr : r'.val = r.val + 1) (hc : c'.val = c.val + 1) :
    p.bordered r' c' = some (p.entry r c) := by
  grind

/-- Characterization of border entries of `p.bordered`. -/
theorem bordered_eq_none_iff {p : Picture α} {r : Fin (p.rows + 2)}
    {c : Fin (p.cols + 2)} :
    p.bordered r c = none ↔ ¬ (0 < r.val ∧ r.val ≤ p.rows ∧ 0 < c.val ∧ c.val ≤ p.cols) := by
  unfold bordered
  split_ifs <;> simp_all

scoped grind_pattern bordered_eq_none_iff => p.bordered r c

@[simp, scoped grind =] theorem bordered_empty (r : Fin ((empty α).rows + 2))
    (c : Fin ((empty α).cols + 2)) :
    (empty α).bordered r c = none := by
  grind

@[simp, scoped grind =] theorem bordered_map (f : α → Γ) (p : Picture α) (r : Fin (p.rows + 2))
    (c : Fin (p.cols + 2)) :
    (p.map f).bordered r c = (p.bordered r c).map f := by
  by_cases h : 0 < r.val ∧ r.val ≤ p.rows ∧ 0 < c.val ∧ c.val ≤ p.cols <;> grind

/-- Characterization of non-border entries of `p.bordered`. -/
theorem bordered_eq_some_iff {p : Picture α} {r : Fin (p.rows + 2)} {c : Fin (p.cols + 2)} {a : α} :
    p.bordered r c = some a ↔
      ∃ (hr : 0 < r.val ∧ r.val ≤ p.rows) (hc : 0 < c.val ∧ c.val ≤ p.cols),
        p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩ = a := by
  unfold bordered
  split_ifs with h1 h2 h3 h4 <;> simp_all

/-- Horizontally adjacent non-border cells in `p.bordered` come from consecutive columns of `p`. -/
theorem bordered_pair_horiz {p : Picture α} {r : Fin (p.rows + 2)} {c : Fin (p.cols + 1)}
    {a b : α} (h1 : p.bordered r ⟨c.val, by omega⟩ = some a)
    (h2 : p.bordered r ⟨c.val + 1, by omega⟩ = some b) :
    ∃ (hr : 0 < r.val ∧ r.val ≤ p.rows) (hc1 : 0 < c.val) (hc2 : c.val < p.cols),
      p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩ = a ∧
      p.entry ⟨r.val - 1, by omega⟩ ⟨c.val, hc2⟩ = b := by
  exact ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Vertically adjacent non-border cells in `p.bordered` come from consecutive rows of `p`. -/
theorem bordered_pair_vert {p : Picture α} {r : Fin (p.rows + 1)} {c : Fin (p.cols + 2)}
    {a b : α} (h1 : p.bordered ⟨r.val, by omega⟩ c = some a)
    (h2 : p.bordered ⟨r.val + 1, by omega⟩ c = some b) :
    ∃ (hr1 : 0 < r.val) (hr2 : r.val < p.rows) (hc : 0 < c.val ∧ c.val ≤ p.cols),
      p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩ = a ∧
      p.entry ⟨r.val, hr2⟩ ⟨c.val - 1, by omega⟩ = b := by
  exact ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- The `2 × 2` window of the bordered picture `p̂` whose top-left corner sits at `(r, c)`. -/
@[expose] def window (p : Picture α) (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) : Tile α where
  topLeft := p.bordered ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
  topRight := p.bordered ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩
  bottomLeft := p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩
  bottomRight := p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩

/-- Top-left entry of `p.window r c`. -/
@[simp, scoped grind =] theorem window_topLeft (p : Picture α) (r : Fin (p.rows + 1))
    (c : Fin (p.cols + 1)) :
    (p.window r c).topLeft = p.bordered ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ := rfl

/-- Top-right entry of `p.window r c`. -/
@[simp, scoped grind =] theorem window_topRight (p : Picture α) (r : Fin (p.rows + 1))
    (c : Fin (p.cols + 1)) :
    (p.window r c).topRight = p.bordered ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩ := rfl

/-- Bottom-left entry of `p.window r c`. -/
@[simp, scoped grind =] theorem window_bottomLeft (p : Picture α) (r : Fin (p.rows + 1))
    (c : Fin (p.cols + 1)) :
    (p.window r c).bottomLeft = p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩ := rfl

/-- Bottom-right entry of `p.window r c`. -/
@[simp, scoped grind =] theorem window_bottomRight (p : Picture α) (r : Fin (p.rows + 1))
    (c : Fin (p.cols + 1)) :
    (p.window r c).bottomRight = p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ := rfl

theorem window_eq {p : Picture α} {r : Fin (p.rows + 1)} {c : Fin (p.cols + 1)}
    {tl tr bl br : Option α}
    (htl : p.bordered ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = tl)
    (htr : p.bordered ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩ = tr)
    (hbl : p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩ = bl)
    (hbr : p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ = br) :
    p.window r c = ⟨tl, tr, bl, br⟩ := by
  ext1 <;> simp [htl, htr, hbl, hbr]

@[simp, scoped grind =] theorem window_map (f : α → Γ) (p : Picture α) (r : Fin (p.rows + 1))
    (c : Fin (p.cols + 1)) :
    (p.map f).window r c = (p.window r c).map f := by
  simp [window, Tile.map]

@[simp, scoped grind =] theorem window_empty (r : Fin ((empty α).rows + 1))
    (c : Fin ((empty α).cols + 1)) :
    (empty α).window r c = Tile.allBorder := by
  ext1 <;> simp

theorem window_ne_allBorder_of_isNonempty {p : Picture α} (hp : p.IsNonempty)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) : p.window r c ≠ Tile.allBorder := by
  intro h
  have htl : (p.window r c).topLeft = none := congrArg Tile.topLeft h
  have htr : (p.window r c).topRight = none := congrArg Tile.topRight h
  have hbl : (p.window r c).bottomLeft = none := congrArg Tile.bottomLeft h
  have hbr : (p.window r c).bottomRight = none := congrArg Tile.bottomRight h
  grind

/-- A nonempty picture has height `1` if and only if no `2 × 2` window has two vertically adjacent
non-border entries in its right column. -/
theorem rows_eq_one_iff_not_vert_isSome {p : Picture α} (hp : p.IsNonempty) :
    p.rows = 1 ↔ ∀ (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)),
      ¬ ((p.window r c).topRight.isSome ∧ (p.window r c).bottomRight.isSome) := by
  constructor
  · intro h1 r c ⟨ht, hb⟩
    obtain ⟨_, htr⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨_, hbr⟩ := Option.isSome_iff_exists.1 hb
    grind
  · intro hno
    by_contra h
    have := hno ⟨1, by grind⟩ ⟨0, by grind⟩
    grind

/-- A nonempty picture has width `1` if and only if no `2 × 2` window has two horizontally adjacent
non-border entries in its bottom row. -/
theorem cols_eq_one_iff_not_horiz_isSome {p : Picture α} (hp : p.IsNonempty) :
    p.cols = 1 ↔ ∀ (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)),
      ¬ ((p.window r c).bottomLeft.isSome ∧ (p.window r c).bottomRight.isSome) := by
  constructor
  · intro h1 r c ⟨hl, hr⟩
    obtain ⟨_, hbl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨_, hbr⟩ := Option.isSome_iff_exists.1 hr
    grind
  · intro hno
    by_contra h
    have := hno ⟨0, by grind⟩ ⟨1, by grind⟩
    grind

/-- The set `B_{2,2}(p̂)` of all `2 × 2` windows occurring in the bordered picture `p̂`
[GiammarresiRestivo1997, §7.1]. -/
@[expose] def tileSet (p : Picture α) : Set (Tile α) :=
  {t | ∃ r c, p.window r c = t}

/-- The all-border tile belongs to `p.tileSet` if and only if `p` is the empty picture `Λ`. -/
theorem allBorder_mem_tileSet_iff (p : Picture α) :
    Tile.allBorder ∈ p.tileSet ↔ p = empty α := by
  rw [← not_isNonempty_iff_eq_empty]
  constructor
  · rintro ⟨r, c, hrc⟩ hp
    exact window_ne_allBorder_of_isNonempty hp r c hrc
  · intro hp
    obtain rfl := not_isNonempty_iff_eq_empty.1 hp
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, window_empty _ _⟩

/-! ### Local picture languages (`LOC`) -/

/-- A picture `p` is **local** with respect to a set of allowed `2 × 2` bordered tiles `Θ` when
every `2 × 2` window of `p̂` belongs to `Θ` (`B_{2,2}(p̂) ⊆ Θ`). -/
@[expose] def IsLocal (Θ : Set (Tile α)) (p : Picture α) : Prop :=
  ∀ (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)), p.window r c ∈ Θ

theorem isLocal_iff_tileSet_subset {Θ : Set (Tile α)} {p : Picture α} :
    p.IsLocal Θ ↔ p.tileSet ⊆ Θ := by
  constructor
  · rintro h _ ⟨r, c, rfl⟩
    exact h r c
  · intro h r c
    exact h ⟨r, c, rfl⟩

@[simp, scoped grind =] theorem isLocal_empty_iff {Θ : Set (Tile α)} :
    (empty α).IsLocal Θ ↔ Tile.allBorder ∈ Θ := by
  constructor
  · intro h; simpa using h ⟨0, by omega⟩ ⟨0, by omega⟩
  · intro h r c; simpa using h

/-- The local picture language defined by a set of `2 × 2` bordered tiles `Θ`. -/
@[expose] def localLanguage (Θ : Set (Tile α)) : Set (Picture α) :=
  {p | p.IsLocal Θ}

/-- The local language of `{Tile.allBorder}` consists solely of the empty picture `Λ`. -/
theorem localLanguage_singleton_allBorder :
    localLanguage ({Tile.allBorder} : Set (Tile α)) = {empty α} := by
  ext p
  simp only [localLanguage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    ← not_isNonempty_iff_eq_empty]
  constructor
  · intro h hp
    exact window_ne_allBorder_of_isNonempty hp ⟨0, by omega⟩ ⟨0, by omega⟩ (h _ _)
  · intro hp
    obtain rfl := not_isNonempty_iff_eq_empty.1 hp
    exact isLocal_empty_iff.2 (Set.mem_singleton _)

/-- A picture language is **local** (`LOC`) when it is `localLanguage Θ` for some tile set `Θ`
[GiammarresiRestivo1997, §7.1]. -/
@[expose] def IsLocalLanguage (L : Set (Picture α)) : Prop :=
  ∃ Θ : Set (Tile α), localLanguage Θ = L

/-! ### Tiling systems and recognizable picture languages (`REC`) -/

/-- A **tiling system** over external alphabet `Σ` with finite local alphabet `Γ`, set of allowed
`2 × 2` bordered tiles `tiles`, and letter-to-letter projection `proj : Γ → Σ`
[GiammarresiRestivo1997, §7.2]. -/
structure TilingSystem (α : Type u) (Γ : Type v) where
  /-- Finiteness of the local alphabet. -/
  [finite : Finite Γ]
  /-- Allowed `2 × 2` bordered tiles over `Γ`. -/
  tiles : Set (Tile Γ)
  /-- Letter-to-letter projection onto `Σ`. -/
  proj : Γ → α

namespace TilingSystem

/-- The picture language recognized by a tiling system `T`: the projection along `T.proj` of the
local picture language `localLanguage T.tiles`. -/
@[expose] def language (T : TilingSystem α Γ) : Set (Picture α) :=
  Picture.map T.proj '' localLanguage T.tiles

@[simp] theorem mem_language {T : TilingSystem α Γ} {p : Picture α} :
    p ∈ T.language ↔ ∃ q : Picture Γ, q.IsLocal T.tiles ∧ q.map T.proj = p :=
  Iff.rfl

/-- Post-compose the projection of a tiling system with a letter map `f : Σ → Δ`. -/
@[expose] def map (f : α → Δ) (T : TilingSystem α Γ) : TilingSystem Δ Γ where
  finite := T.finite
  tiles := T.tiles
  proj := f ∘ T.proj

theorem language_map (f : α → Δ) (T : TilingSystem α Γ) :
    (T.map f).language = Picture.map f '' T.language := by
  ext p
  simp only [mem_language, Set.mem_image, map]
  constructor
  · rintro ⟨q, hloc, rfl⟩
    exact ⟨q.map T.proj, ⟨q, hloc, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hloc, rfl⟩, rfl⟩
    exact ⟨q, hloc, rfl⟩

/-- Reindex the local alphabet of a tiling system along a bijection `e : Γ' ≃ Γ`. -/
@[expose] def reindex {Γ' : Type w} (e : Γ' ≃ Γ) (T : TilingSystem α Γ) : TilingSystem α Γ' where
  finite := have := T.finite; Finite.of_equiv Γ e.symm
  tiles := {t | t.map e ∈ T.tiles}
  proj := T.proj ∘ e

theorem language_reindex {Γ' : Type w} (e : Γ' ≃ Γ) (T : TilingSystem α Γ) :
    (T.reindex e).language = T.language := by
  ext p
  simp only [mem_language, reindex]
  constructor
  · rintro ⟨q, hloc, rfl⟩
    exact ⟨q.map e, fun r c => (window_map e q r c).symm ▸ hloc r c, rfl⟩
  · rintro ⟨q, hloc, rfl⟩
    refine ⟨q.map e.symm, fun r c => ?_, by rw [Picture.map_comp]; congr 1; funext a; simp⟩
    change ((q.map e.symm).window r c).map e ∈ T.tiles
    rw [window_map e.symm q r c, Tile.map_comp,
      show e ∘ e.symm = id from funext e.apply_symm_apply, Tile.map_id]
    exact hloc r c

/-- Acceptance of the empty picture `Λ` depends solely on whether `Tile.allBorder ∈ T.tiles`. -/
theorem mem_language_empty (T : TilingSystem α Γ) :
    empty α ∈ T.language ↔ Tile.allBorder ∈ T.tiles := by
  constructor
  · rintro ⟨q, hloc, hmap⟩
    have hq : q = empty Γ := not_isNonempty_iff_eq_empty.1 fun hne =>
      not_isNonempty_empty (hmap ▸ (isNonempty_map_iff T.proj q).2 hne)
    subst hq
    exact isLocal_empty_iff.1 hloc
  · intro hall
    exact ⟨empty Γ, isLocal_empty_iff.2 hall, map_empty T.proj⟩

end TilingSystem

/-- A picture language is **recognizable** (`REC`) when it is the language of some finite-alphabet
tiling system [GiammarresiRestivo1997, §7.2]. -/
@[expose] def IsRecognizable (L : Set (Picture α)) : Prop :=
  ∃ (Γ : Type) (T : TilingSystem α Γ), T.language = L

/-- Every tiling system with local alphabet in any universe recognizes a recognizable language. -/
theorem TilingSystem.isRecognizable (T : TilingSystem α Γ) : IsRecognizable T.language := by
  classical
  have := T.finite
  let _ := Fintype.ofFinite Γ
  exact ⟨Fin (Fintype.card Γ), T.reindex (Fintype.equivFin Γ).symm, T.language_reindex _⟩

/-- Every local picture language over a finite alphabet is recognizable (`LOC ⊆ REC`). -/
theorem IsRecognizable.of_local [Finite α] {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsRecognizable L := by
  obtain ⟨Θ, rfl⟩ := hL
  let T : TilingSystem α α := { tiles := Θ, proj := id }
  have hlang : T.language = localLanguage Θ := by
    ext p
    simp [localLanguage, T]
  exact hlang ▸ T.isRecognizable

/-- Recognizable picture languages are closed under letter-to-letter projections. -/
theorem IsRecognizable.map (f : α → Δ) {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.map f '' L) := by
  obtain ⟨Γ, T, rfl⟩ := hL
  exact ⟨Γ, T.map f, T.language_map f⟩

/-- Adjusting membership of the empty picture `Λ` preserves recognizability: adding or removing
`Tile.allBorder` affects only `Picture.empty α`. -/
theorem IsRecognizable.of_eq_on_isNonempty {L₁ L₂ : Set (Picture α)} (h₁ : IsRecognizable L₁)
    (hpos : ∀ p : Picture α, p.IsNonempty → (p ∈ L₁ ↔ p ∈ L₂)) :
    IsRecognizable L₂ := by
  obtain ⟨Γ, T, hT⟩ := h₁
  classical
  let Θ' : Set (Tile Γ) :=
    if Picture.empty α ∈ L₂ then insert Tile.allBorder T.tiles else T.tiles \ {Tile.allBorder}
  let T' : TilingSystem α Γ := { finite := T.finite, tiles := Θ', proj := T.proj }
  refine ⟨Γ, T', Set.ext fun p => ?_⟩
  by_cases hp : p.IsNonempty
  · rw [← hpos p hp, ← hT]
    simp only [TilingSystem.mem_language, T']
    refine exists_congr fun q => and_congr_left fun hq => ?_
    have hqne : q.IsNonempty := by grind
    refine forall₂_congr fun r c => ?_
    have hne := window_ne_allBorder_of_isNonempty hqne r c
    by_cases hE : Picture.empty α ∈ L₂ <;> simp [Θ', hE, hne]
  · obtain rfl := not_isNonempty_iff_eq_empty.1 hp
    rw [T'.mem_language_empty]
    by_cases hE : Picture.empty α ∈ L₂ <;> simp [T', Θ', hE]

/-- Construct recognizability of a language `L` by exhibiting a finite-alphabet tiling system
whose language agrees with `L` on all nonempty pictures. -/
theorem IsRecognizable.of_tilingOnNonempty {Γ : Type v} [Finite Γ]
    (Θ : Set (Tile Γ)) (proj : Γ → α) {L : Set (Picture α)}
    (hpos : ∀ p : Picture α, p.IsNonempty →
      ((∃ q : Picture Γ, q.IsLocal Θ ∧ q.map proj = p) ↔ p ∈ L)) :
    IsRecognizable L :=
  ({ tiles := Θ, proj := proj } : TilingSystem α Γ).isRecognizable.of_eq_on_isNonempty
    fun p hp => hpos p hp

end Picture

/-! ### Comparison with `Cslib.WangTile.Rectangle` -/

namespace WangTile

/-- Local `2 × 2` tile constraint for finite Wang-tile rectangles over palette `τ`: every
non-border cell belongs to `τ`, horizontally adjacent cells match `right = left`, and vertically
adjacent cells match `bottom.top = top.bottom`. -/
structure LocalTileOk (τ : List WangTile) (t : Picture.Tile WangTile) : Prop where
  /-- Top-left non-border cell belongs to `τ`. -/
  mem_topLeft : ∀ a, t.topLeft = some a → a ∈ τ
  /-- Top-right non-border cell belongs to `τ`. -/
  mem_topRight : ∀ a, t.topRight = some a → a ∈ τ
  /-- Bottom-left non-border cell belongs to `τ`. -/
  mem_bottomLeft : ∀ a, t.bottomLeft = some a → a ∈ τ
  /-- Bottom-right non-border cell belongs to `τ`. -/
  mem_bottomRight : ∀ a, t.bottomRight = some a → a ∈ τ
  /-- Top-row horizontal color matching. -/
  horiz_top : ∀ a b, t.topLeft = some a → t.topRight = some b → a.right = b.left
  /-- Bottom-row horizontal color matching. -/
  horiz_bottom : ∀ a b, t.bottomLeft = some a → t.bottomRight = some b → a.right = b.left
  /-- Left-column vertical color matching. -/
  vert_left : ∀ a b, t.topLeft = some a → t.bottomLeft = some b → b.top = a.bottom
  /-- Right-column vertical color matching. -/
  vert_right : ∀ a b, t.topRight = some a → t.bottomRight = some b → b.top = a.bottom

/-- The local `2 × 2` bordered tile set encoding finite Wang-tile rectangles over palette `τ`
(accounting for the downward row index of `Picture` versus the upward vertical index of
`WangTile.Rectangle`). -/
@[expose] def localTiles (τ : List WangTile) : Set (Picture.Tile WangTile) :=
  {t | LocalTileOk τ t}

/-- View a `WangTile.Rectangle τ w h` (with valid picture dimensions `w = 0 ↔ h = 0`) as an
`h × w` `Picture WangTile` by reversing the vertical axis from southwest-origin coordinates to
matrix row coordinates. -/
@[expose] def Rectangle.toPicture {τ : List WangTile} {w h : ℕ} (R : Rectangle τ w h)
    (hdim : w = 0 ↔ h = 0) : Picture WangTile where
  rows := h
  cols := w
  empty_iff := hdim.symm
  entry r c := R.tile c ⟨h - 1 - r.val, by omega⟩

/-- Number of rows of `R.toPicture hdim`. -/
@[simp] theorem Rectangle.toPicture_rows {τ : List WangTile} {w h : ℕ}
    (R : Rectangle τ w h) (hdim : w = 0 ↔ h = 0) : (R.toPicture hdim).rows = h := rfl

/-- Number of columns of `R.toPicture hdim`. -/
@[simp] theorem Rectangle.toPicture_cols {τ : List WangTile} {w h : ℕ}
    (R : Rectangle τ w h) (hdim : w = 0 ↔ h = 0) : (R.toPicture hdim).cols = w := rfl

/-- Entry of `R.toPicture hdim` at matrix coordinates `(r, c)`. -/
@[simp] theorem Rectangle.toPicture_entry {τ : List WangTile} {w h : ℕ}
    (R : Rectangle τ w h) (hdim : w = 0 ↔ h = 0) (r : Fin h) (c : Fin w) :
    (R.toPicture hdim).entry r c = R.tile c ⟨h - 1 - r.val, by omega⟩ := rfl

attribute [scoped grind =]
  Rectangle.toPicture_rows Rectangle.toPicture_cols Rectangle.toPicture_entry

open scoped Picture in
theorem Rectangle.isLocal_toPicture {τ : List WangTile} {w h : ℕ} (R : Rectangle τ w h)
    (hdim : w = 0 ↔ h = 0) : (R.toPicture hdim).IsLocal (localTiles τ) := by
  intro r c
  have hRrows : (R.toPicture hdim).rows = h := rfl
  have hRcols : (R.toPicture hdim).cols = w := rfl
  have hmem (r' : Fin (h + 2)) (c' : Fin (w + 2)) (a : WangTile)
      (ha : (R.toPicture hdim).bordered r' c' = some a) : a ∈ τ := by
    obtain ⟨_, _, rfl⟩ := Picture.bordered_eq_some_iff.1 ha
    exact R.mem _ _
  have hhoriz (r' : Fin (h + 2)) (c' : Fin (w + 1)) (a b : WangTile)
      (ha : (R.toPicture hdim).bordered r' ⟨c'.val, by omega⟩ = some a)
      (hb : (R.toPicture hdim).bordered r' ⟨c'.val + 1, by omega⟩ = some b) :
      a.right = b.left := by
    have := R.horizontal ⟨c'.val - 1, by grind⟩ ⟨h - 1 - (r'.val - 1), by grind⟩ (by grind)
    grind
  have hvert (r' : Fin (h + 1)) (c' : Fin (w + 2)) (a b : WangTile)
      (ha : (R.toPicture hdim).bordered ⟨r'.val, by omega⟩ c' = some a)
      (hb : (R.toPicture hdim).bordered ⟨r'.val + 1, by omega⟩ c' = some b) :
      b.top = a.bottom := by
    have := R.vertical ⟨c'.val - 1, by grind⟩ ⟨h - 1 - r'.val, by grind⟩ (by grind)
    grind
  exact ⟨hmem ⟨r.val, by omega⟩ ⟨c.val, by omega⟩,
    hmem ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩,
    hmem ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩,
    hmem ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩,
    hhoriz ⟨r.val, by omega⟩ c, hhoriz ⟨r.val + 1, by omega⟩ c,
    hvert r ⟨c.val, by omega⟩, hvert r ⟨c.val + 1, by omega⟩⟩

open scoped Picture in
/-- Every finite `WangTile.Rectangle τ w h` with valid picture dimensions (`w = 0 ↔ h = 0`)
corresponds bijectively to an `h × w` `Picture WangTile` satisfying the local `2 × 2` bordered
tile constraint `WangTile.localTiles τ`. -/
def rectangleEquivLocalPicture (τ : List WangTile) (w h : ℕ) (hdim : w = 0 ↔ h = 0) :
    Rectangle τ w h ≃ {p : Picture WangTile // p.rows = h ∧ p.cols = w ∧ p.IsLocal (localTiles τ)}
    where
  toFun R := ⟨R.toPicture hdim, rfl, rfl, R.isLocal_toPicture hdim⟩
  invFun := fun ⟨p, hr, hc, hloc⟩ =>
    { tile := fun i j => p.entry ⟨h - 1 - j.val, by omega⟩ ⟨i.val, by omega⟩
      mem := fun i j =>
        (hloc ⟨h - 1 - j.val, by omega⟩ ⟨i.val, by omega⟩).mem_bottomRight _ (by grind)
      horizontal := fun i j hi =>
        (hloc ⟨h - 1 - j.val, by omega⟩ ⟨i.val + 1, by omega⟩).horiz_bottom _ _ (by grind)
          (by grind)
      vertical := fun i j hj =>
        (hloc ⟨h - 1 - (j.val + 1) + 1, by omega⟩ ⟨i.val, by omega⟩).vert_right _ _ (by grind)
          (by grind) }
  left_inv R := by
    cases R
    simp only [Rectangle.toPicture, Rectangle.mk.injEq]
    funext i j
    grind
  right_inv := fun ⟨p, hr, hc, hloc⟩ => Subtype.ext <|
    Picture.ext hr.symm hc.symm fun r c =>
      congrArg₂ p.entry (Fin.ext (by
        have : r.val < h := r.isLt
        change h - 1 - (h - 1 - r.val) = r.val
        omega)) rfl

@[simp] theorem rectangleEquivLocalPicture_apply {τ : List WangTile} {w h : ℕ}
    (hdim : w = 0 ↔ h = 0) (R : Rectangle τ w h) :
    (rectangleEquivLocalPicture τ w h hdim R).val = R.toPicture hdim := by
  rfl

end WangTile

end Cslib

/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Picture.Basic
public import CslibFrontier.Logics.FirstOrder.Locality.Gaifman
public import CslibFrontier.Logics.SecondOrder.Monadic
import CslibFrontier.Logics.FirstOrder.Basic
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Tactic.FinCases

/-!
# Picture relational structures, existential MSO, and `REC ⊆ EMSO`

Following [GiammarresiRestivo1997, §8.2] and [GiammarresiRestivoSeibertThomas1996], a finite
rectangular picture `p : Picture Σ` is modeled as the relational structure
`M_p = (p.Pos, S₁, S₂, (P_a)_{a ∈ Σ})`, where:

* `p.Pos` is the finite grid of positions `(row, col) : Fin p.rows × Fin p.cols` (empty iff
  `p = Picture.empty Σ`),
* `S₁` (`Picture.Rel.succRow`) is the vertical successor relation `(r, c) ↦ (r + 1, c)`,
* `S₂` (`Picture.Rel.succCol`) is the horizontal successor relation `(r, c) ↦ (r, c + 1)`, and
* `P_a` (`Picture.Rel.label a`) is the unary predicate `p.entry r c = a`.

Existential monadic second-order definability (`Picture.EMSODefinable`) reuses `Cslib.Logic.ESO`
(`ESO.Sentence` and `ESO.Sentence.IsMonadic`) directly: a picture language `L : Set (Picture Σ)` is
EMSO-definable when some monadic existential second-order sentence
`Φ : ESO.Sentence (Picture.language Σ)` holds on `p.Pos` if and only if `p ∈ L`. Matching
[GiammarresiRestivo1997, §8.2], `EMSODefinable` quantifies over picture structures `p.Pos` rather
than all finite `Bundled (Picture.language Σ).Structure`s as in `ESO.MonadicDefinable` (whose domain
includes arbitrary non-grid and disconnected structures, whereas the class of rectangular grids is
not monadic ESO-definable).

This module establishes:

1. **Grid Gaifman geometry:** the Gaifman graph of `p.Pos` over `Picture.language Σ` is the
   four-neighbor grid graph, its extended distance equals Manhattan (`L₁`) distance
   (`Picture.edist_eq_manhattan`), and every radius-`s` single-point ball has cardinality at most
   `(2 * s + 1) ^ 2` (`Picture.ncard_ball_le`).
2. **Tiling-recognizable implies EMSO-definable (`REC ⊆ EMSO`):** every tiling system `T` compiles
   to a monadic ESO sentence `T.toESO` whose unary relation variables encode the local alphabet
   labeling and whose first-order matrix checks the partition, letter projection, all nine
   bordered `2 × 2` window classes via FO-defined boundary predicates, and the empty-picture
   all-border tile condition (`Picture.TilingSystem.realize_toESO`,
   `Picture.IsRecognizable.emsoDefinable`).

## Main definitions

* `Cslib.Picture.Pos`: position domain `Fin p.rows × Fin p.cols` carrying the relational structure
  of `p`.
* `Cslib.Picture.Rel`, `Cslib.Picture.language`: the picture signature `{S₁, S₂, (P_a)_{a ∈ Σ}}`.
* `Cslib.Picture.EMSODefinable`, `Cslib.Picture.FODefinable`: existential MSO and first-order
  definability of picture languages.
* `Cslib.Picture.manhattan`: Manhattan (`L₁`) distance between grid positions.
* `Cslib.Picture.TilingSystem.toESO`: translation of a tiling system into a monadic ESO sentence.

## Main results

* `Cslib.Picture.edist_eq_manhattan`, `Cslib.Picture.ncard_ball_le`: Gaifman distance equals
  Manhattan distance and balls have quadratic size bound.
* `Cslib.Picture.TilingSystem.isMonadic_toESO`, `Cslib.Picture.TilingSystem.realize_toESO`:
  correctness of the `REC → EMSO` translation.
* `Cslib.Picture.IsRecognizable.emsoDefinable`: every tiling-recognizable picture language is
  existential MSO-definable (`REC ⊆ EMSO`, first half of [GiammarresiRestivo1997, Theorem 8.2]).

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997], §8.2,
  Theorem 8.2
* [D. Giammarresi, A. Restivo, S. Seibert, and W. Thomas, *Monadic Second-Order Logic over
  Rectangular Pictures and Recognizability by Tiling Systems*][GiammarresiRestivoSeibertThomas1996]
-/

public section

universe u v

open FirstOrder Language Structure Cslib.Logic

namespace Cslib.Picture

variable {α : Type u}

/-! ### Picture positions and relational signature -/

/-- The domain of positions of a picture `p`, carrying `p`'s relational structure. -/
@[ext]
structure Pos (p : Picture α) where
  /-- Row index (`0`-based, increasing downward). -/
  row : Fin p.rows
  /-- Column index (`0`-based, increasing rightward). -/
  col : Fin p.cols

instance (p : Picture α) : DecidableEq p.Pos
  | ⟨r₁, c₁⟩, ⟨r₂, c₂⟩ =>
    if hr : r₁ = r₂ then
      if hc : c₁ = c₂ then isTrue (by rw [hr, hc])
      else isFalse fun h => hc (congrArg Pos.col h)
    else isFalse fun h => hr (congrArg Pos.row h)

instance (p : Picture α) : Fintype p.Pos :=
  Fintype.ofEquiv (Fin p.rows × Fin p.cols)
    ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.row, x.col), fun _ => rfl, fun _ => rfl⟩

@[scoped grind =] theorem nonempty_pos_iff (p : Picture α) : Nonempty p.Pos ↔ p.IsNonempty := by
  constructor
  · rintro ⟨⟨r, c⟩⟩
    exact ⟨Fin.pos r, Fin.pos c⟩
  · rintro ⟨hr, hc⟩
    exact ⟨⟨⟨0, hr⟩, ⟨0, hc⟩⟩⟩

/-- Relation symbols of the picture signature `{S₁, S₂, (P_a)_{a ∈ Σ}}`
[GiammarresiRestivo1997, §8.2]. -/
inductive Rel (α : Type u) : ℕ → Type u
  /-- Unary letter predicate `P_a(x)`. -/
  | label (a : α) : Rel α 1
  /-- Binary vertical (row) successor relation `S₁(x, y)`: `(r, c) ↦ (r + 1, c)`. -/
  | succRow : Rel α 2
  /-- Binary horizontal (column) successor relation `S₂(x, y)`: `(r, c) ↦ (r, c + 1)`. -/
  | succCol : Rel α 2

/-- The first-order relational language of pictures over `Σ`: unary letter predicates
`(P_a)_{a ∈ Σ}` and binary vertical (`S₁`) and horizontal (`S₂`) successor relations
[GiammarresiRestivo1997, §8.2]. -/
@[expose] def language (α : Type u) : FirstOrder.Language.{0, u} where
  Functions _ := PEmpty
  Relations := Rel α

instance (α : Type u) : (Picture.language α).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty PEmpty)

/-- The relational structure `M_p = (dom(p), S₁, S₂, (P_a)_{a ∈ Σ})` of a picture `p`. -/
@[instance_reducible]
instance instStructurePos (p : Picture α) : (Picture.language α).Structure p.Pos where
  funMap f := PEmpty.elim f
  RelMap
    | .label a, x => p.entry (x 0).row (x 0).col = a
    | .succRow, x => (x 0).row.val + 1 = (x 1).row.val ∧ (x 0).col = (x 1).col
    | .succCol, x => (x 0).row = (x 1).row ∧ (x 0).col.val + 1 = (x 1).col.val

@[simp, scoped grind =] theorem relMap_label (p : Picture α) (a : α) (x : Fin 1 → p.Pos) :
    RelMap (L := Picture.language α) (.label a) x ↔ p.entry (x 0).row (x 0).col = a :=
  Iff.rfl

@[simp, scoped grind =] theorem relMap_succRow (p : Picture α) (x : Fin 2 → p.Pos) :
    RelMap (L := Picture.language α) .succRow x ↔
      (x 0).row.val + 1 = (x 1).row.val ∧ (x 0).col = (x 1).col :=
  Iff.rfl

@[simp, scoped grind =] theorem relMap_succCol (p : Picture α) (x : Fin 2 → p.Pos) :
    RelMap (L := Picture.language α) .succCol x ↔
      (x 0).row = (x 1).row ∧ (x 0).col.val + 1 = (x 1).col.val :=
  Iff.rfl

/-! ### EMSO and FO definability -/

/-- A picture language is **existential MSO-definable** (`EMSO`) when some monadic existential
second-order sentence over `Picture.language Σ` holds in `p.Pos` if and only if `p ∈ L`
[GiammarresiRestivo1997, §8.2]. Unlike `ESO.MonadicDefinable`, quantification ranges over picture
structures `p.Pos` (`p : Picture Σ`) rather than arbitrary finite `{S₁, S₂, (P_a)}`-structures,
since rectangular gridness is not monadic ESO-definable. -/
@[expose] def EMSODefinable (L : Set (Picture α)) : Prop :=
  ∃ Φ : ESO.Sentence (Picture.language α), Φ.IsMonadic ∧ ∀ p : Picture α, p ∈ L ↔ Φ.Realize p.Pos

/-- A picture language is **first-order definable** (`FO`) when some first-order sentence over
`Picture.language Σ` holds in `p.Pos` if and only if `p ∈ L`. -/
@[expose] def FODefinable (L : Set (Picture α)) : Prop :=
  ∃ φ : (Picture.language α).Sentence, ∀ p : Picture α, p ∈ L ↔ p.Pos ⊨ φ

theorem FODefinable.emsoDefinable {L : Set (Picture α)} (h : FODefinable L) : EMSODefinable L := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.ofSentence φ, ESO.Sentence.isMonadic_ofSentence φ,
    fun p => by rw [hφ p, ESO.Sentence.realize_ofSentence]⟩

/-! ### Grid Gaifman graph and Manhattan distance -/

/-- Manhattan (`L₁`) distance between two positions in a picture. -/
@[expose] def manhattan {p : Picture α} (x y : p.Pos) : ℕ :=
  Int.natAbs ((x.row.val : ℤ) - y.row.val) + Int.natAbs ((x.col.val : ℤ) - y.col.val)

/-- Adjacency in the Gaifman graph of `p.Pos` is four-neighbor grid adjacency. -/
theorem gaifmanGraph_adj {p : Picture α} {x y : p.Pos} :
    (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).Adj x y ↔
      ((x.row.val + 1 = y.row.val ∨ y.row.val + 1 = x.row.val) ∧ x.col = y.col) ∨
      (x.row = y.row ∧ (x.col.val + 1 = y.col.val ∨ y.col.val + 1 = x.col.val)) := by
  rw [FO.Locality.gaifmanGraph_adj]
  constructor
  · rintro ⟨hne, l, R, t, hR, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    cases R with
    | label a => exact absurd (congrArg t (Subsingleton.elim i j)) hne
    | succRow =>
      rw [relMap_succRow] at hR
      fin_cases i <;> fin_cases j <;> simp_all
    | succCol =>
      rw [relMap_succCol] at hR
      fin_cases i <;> fin_cases j <;> simp_all
  · rintro (⟨hr | hr, hc⟩ | ⟨hr, hc | hc⟩)
    · exact ⟨by grind, 2, .succRow, ![x, y], ⟨hr, hc⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
    · exact ⟨by grind, 2, .succRow, ![y, x], ⟨hr, hc.symm⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨by grind, 2, .succCol, ![x, y], ⟨hr, hc⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
    · exact ⟨by grind, 2, .succCol, ![y, x], ⟨hr.symm, hc⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩

private theorem manhattan_le_length {p : Picture α} {x y : p.Pos}
    (w : (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).Walk x y) :
    manhattan x y ≤ w.length := by
  induction w with
  | nil => simp [manhattan]
  | @cons u v z huv q ih =>
    have huv' := gaifmanGraph_adj.1 huv
    rw [SimpleGraph.Walk.length_cons]
    simp only [manhattan] at ih ⊢
    rcases huv' with ⟨h | h, hc⟩ | ⟨hr, h | h⟩ <;> simp_all <;> omega

/-- Along any sequence of vertices `f : Fin m → p.Pos` whose consecutive entries are adjacent in
the Gaifman graph, the extended distance between `f i` and `f j` is at most `|i - j|`. -/
private theorem edist_line_le {p : Picture α} {m : ℕ} (f : Fin m → p.Pos)
    (hadj : ∀ (k : ℕ) (hk : k + 1 < m),
      (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).Adj
        (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)) :
    ∀ (d : ℕ) (i j : Fin m), Int.natAbs ((i.val : ℤ) - j.val) = d →
      (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist (f i) (f j) ≤ d
  | 0, i, j, h => by
    have : i = j := Fin.ext (by omega)
    subst this
    simp
  | d + 1, i, j, h => by
    have hstep (i' : Fin m)
        (h1 : (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).Adj (f i) (f i'))
        (h2 : Int.natAbs ((i'.val : ℤ) - j.val) = d) :
        (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist (f i) (f j) ≤ (d + 1 : ℕ) :=
      calc (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist (f i) (f j)
          ≤ _ + _ := SimpleGraph.edist_triangle
        _ ≤ 1 + (d : ℕ∞) := add_le_add
            (SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl h1))
            (edist_line_le f hadj d i' j h2)
        _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; exact add_comm 1 (d : ℕ∞)
    by_cases hlt : i.val < j.val
    · exact hstep ⟨i.val + 1, by omega⟩ (hadj i.val (by omega)) (by dsimp only; omega)
    · exact hstep ⟨i.val - 1, by omega⟩
        (by simpa [show i.val - 1 + 1 = i.val by omega] using (hadj (i.val - 1) (by omega)).symm)
        (by dsimp only; omega)

/-- Extended Gaifman distance on a picture equals Manhattan (`L₁`) distance. -/
theorem edist_eq_manhattan {p : Picture α} (x y : p.Pos) :
    (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist x y = (manhattan x y : ℕ∞) := by
  apply le_antisymm
  · have h1 := edist_line_le (fun r => (⟨r, x.col⟩ : p.Pos))
      (fun k hk => gaifmanGraph_adj.2 (Or.inl ⟨Or.inl rfl, rfl⟩)) _ x.row y.row rfl
    have h2 := edist_line_le (fun c => (⟨y.row, c⟩ : p.Pos))
      (fun k hk => gaifmanGraph_adj.2 (Or.inr ⟨rfl, Or.inl rfl⟩)) _ x.col y.col rfl
    calc (FO.Locality.gaifmanGraph (Picture.language α) p.Pos).edist x y
        ≤ _ + _ := SimpleGraph.edist_triangle (v := (⟨y.row, x.col⟩ : p.Pos))
      _ ≤ _ := add_le_add h1 h2
      _ = (manhattan x y : ℕ∞) := by simp [manhattan]
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    dsimp only
    exact_mod_cast manhattan_le_length w

/-- Every radius-`s` single-point ball in a picture has cardinality at most `(2 * s + 1) ^ 2`. -/
theorem ncard_ball_le (p : Picture α) (x : p.Pos) (s : ℕ) :
    (FO.Locality.ball (Picture.language α) (fun _ : Fin 1 => x) s).ncard ≤ (2 * s + 1) ^ 2 := by
  let B := FO.Locality.ball (Picture.language α) (fun _ : Fin 1 => x) s
  have hman_of {y : p.Pos} (hy : y ∈ B) : manhattan x y ≤ s := by
    have hed := FO.Locality.mem_ball_const.1 hy
    rw [edist_eq_manhattan] at hed
    exact_mod_cast hed
  let emb : B → Fin (2 * s + 1) × Fin (2 * s + 1) := fun ⟨y, hy⟩ =>
    have := hman_of hy
    (⟨y.row.val + s - x.row.val, by simp only [manhattan] at this; omega⟩,
     ⟨y.col.val + s - x.col.val, by simp only [manhattan] at this; omega⟩)
  have hinj : Function.Injective emb := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    have h1 := hman_of hy₁
    have h2 := hman_of hy₂
    have hr := congrArg (fun z => z.1.val) heq
    have hc := congrArg (fun z => z.2.val) heq
    dsimp only [emb] at hr hc
    simp only [manhattan] at h1 h2
    exact Subtype.ext (Pos.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
  have hcard := Nat.card_le_card_of_injective emb hinj
  rw [Nat.card_coe_set_eq] at hcard
  simpa [Nat.card_eq_fintype_card, sq] using hcard

/-! ### `REC ⊆ EMSO`: compiling a tiling system to a monadic ESO sentence -/

namespace TilingSystem

section ToESO

variable {Γ : Type}

/-- Expanded language adding unary relation variables `X_γ` (`γ : Γ`) to `Picture.language α`. -/
private abbrev extLang (α : Type u) (Γ : Type) : FirstOrder.Language.{0, u} :=
  (Picture.language α).sum (ESO.varLanguage fun _ : Γ => 1)

private abbrev labelSym (a : α) : (extLang α Γ).Relations 1 := Sum.inl (.label a)
private abbrev succRowSym : (extLang α Γ).Relations 2 := Sum.inl .succRow
private abbrev succColSym : (extLang α Γ).Relations 2 := Sum.inl .succCol
private abbrev varSym (γ : Γ) : (extLang α Γ).Relations 1 := Sum.inr ⟨γ, rfl⟩

private theorem relMap_labelSym {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) (a : α)
    (x : Fin 1 → p.Pos) :
    @RelMap _ p.Pos
      (@sumStructure (Picture.language α) _ p.Pos _ (ESO.varLanguage.structure R)) 1
      (labelSym a) x ↔ p.entry (x 0).row (x 0).col = a :=
  Iff.rfl

private theorem relMap_succRowSym {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (x : Fin 2 → p.Pos) :
    @RelMap _ p.Pos
      (@sumStructure (Picture.language α) _ p.Pos _ (ESO.varLanguage.structure R)) 2
      succRowSym x ↔ (x 0).row.val + 1 = (x 1).row.val ∧ (x 0).col = (x 1).col :=
  Iff.rfl

private theorem relMap_succColSym {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (x : Fin 2 → p.Pos) :
    @RelMap _ p.Pos
      (@sumStructure (Picture.language α) _ p.Pos _ (ESO.varLanguage.structure R)) 2
      succColSym x ↔ (x 0).row = (x 1).row ∧ (x 0).col.val + 1 = (x 1).col.val :=
  Iff.rfl

private theorem relMap_varSym {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) (γ : Γ)
    (x : Fin 1 → p.Pos) :
    @RelMap _ p.Pos
      (@sumStructure (Picture.language α) _ p.Pos _ (ESO.varLanguage.structure R)) 1
      (varSym γ) x ↔ x ∈ R γ :=
  Iff.rfl

private theorem realize_isTop {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    {V : Type*} (v : V → p.Pos) (u : V) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (FO.isZero (succRowSym (α := α) (Γ := Γ)) u).Realize v) ↔ (v u).row.val = 0 := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  fo_simp [FO.isZero, relMap_succRowSym]
  exact ⟨fun h => by_contra fun hne =>
    h ⟨⟨(v u).row.val - 1, by grind⟩, (v u).col⟩ ⟨by grind, rfl⟩, fun h z hz => by grind⟩

private theorem realize_isBottom {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    {V : Type*} (v : V → p.Pos) (u : V) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (FO.isMax (succRowSym (α := α) (Γ := Γ)) u).Realize v) ↔ (v u).row.val + 1 = p.rows := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  fo_simp [FO.isMax, relMap_succRowSym]
  exact ⟨fun h => by_contra fun hne =>
    h ⟨⟨(v u).row.val + 1, by grind⟩, (v u).col⟩ ⟨rfl, rfl⟩, fun h z hz => by grind⟩

private theorem realize_isLeft {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    {V : Type*} (v : V → p.Pos) (u : V) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (FO.isZero (succColSym (α := α) (Γ := Γ)) u).Realize v) ↔ (v u).col.val = 0 := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  fo_simp [FO.isZero, relMap_succColSym]
  exact ⟨fun h => by_contra fun hne =>
    h ⟨(v u).row, ⟨(v u).col.val - 1, by grind⟩⟩ ⟨rfl, by grind⟩, fun h z hz => by grind⟩

private theorem realize_isRight {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    {V : Type*} (v : V → p.Pos) (u : V) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (FO.isMax (succColSym (α := α) (Γ := Γ)) u).Realize v) ↔ (v u).col.val + 1 = p.cols := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  fo_simp [FO.isMax, relMap_succColSym]
  exact ⟨fun h => by_contra fun hne =>
    h ⟨(v u).row, ⟨(v u).col.val + 1, by grind⟩⟩ ⟨rfl, rfl⟩, fun h z hz => by grind⟩

/-- First-order sentence checking that whenever `k` positions satisfy `guard`, their assigned
`Γ`-labels form a tile `mkTile g ∈ T.tiles`. -/
private noncomputable def checkTile (T : TilingSystem α Γ) {k : ℕ}
    (guard : (extLang α Γ).Formula (Fin k)) (mkTile : (Fin k → Γ) → Tile Γ) :
    (extLang α Γ).Sentence :=
  have := T.finite
  FO.closeAll (Fin k)
    (guard ⟹ Formula.iSup fun g : {g : Fin k → Γ // mkTile g ∈ T.tiles} =>
      Formula.iInf fun i : Fin k => FO.rel₁ (varSym (g.val i)) i)

private theorem realize_checkTile (T : TilingSystem α Γ) {p : Picture α}
    (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) {k : ℕ}
    (guard : (extLang α Γ).Formula (Fin k)) (mkTile : (Fin k → Γ) → Tile Γ) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      p.Pos ⊨ T.checkTile guard mkTile) ↔
      ∀ v : Fin k → p.Pos,
        (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R; guard.Realize v) →
        ∃ g : Fin k → Γ, mkTile g ∈ T.tiles ∧
          ∀ i : Fin k, (![v i] : Fin 1 → p.Pos) ∈ R (g i) := by
  have := T.finite
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  fo_simp [checkTile, relMap_varSym, Subtype.exists]

/-- Corner tile parameterized by `(isBottom, isRight)`. -/
private def cornerTile (bRow bCol : Bool) (γ : Γ) : Tile Γ :=
  ⟨if bRow && bCol then some γ else none,
   if bRow && !bCol then some γ else none,
   if !bRow && bCol then some γ else none,
   if !bRow && !bCol then some γ else none⟩

/-- Horizontal border-edge tile parameterized by `isBottom`. -/
private def horizEdgeTile (bRow : Bool) (a b : Γ) : Tile Γ :=
  if bRow then ⟨some a, some b, none, none⟩ else ⟨none, none, some a, some b⟩

/-- Vertical border-edge tile parameterized by `isRight`. -/
private def vertEdgeTile (bCol : Bool) (a b : Γ) : Tile Γ :=
  if bCol then ⟨some a, none, some b, none⟩ else ⟨none, some a, none, some b⟩

private def cornerGuard (bRow bCol : Bool) : (extLang α Γ).Formula (Fin 1) :=
  (if bRow then FO.isMax succRowSym 0 else FO.isZero succRowSym 0) ⊓
    (if bCol then FO.isMax succColSym 0 else FO.isZero succColSym 0)

private def horizEdgeGuard (bRow : Bool) : (extLang α Γ).Formula (Fin 2) :=
  (if bRow then FO.isMax succRowSym 0 else FO.isZero succRowSym 0) ⊓ FO.rel₂ succColSym 0 1

private def vertEdgeGuard (bCol : Bool) : (extLang α Γ).Formula (Fin 2) :=
  (if bCol then FO.isMax succColSym 0 else FO.isZero succColSym 0) ⊓ FO.rel₂ succRowSym 0 1

private def interiorGuard : (extLang α Γ).Formula (Fin 4) :=
  FO.rel₂ succColSym 0 1 ⊓ FO.rel₂ succRowSym 0 2 ⊓ FO.rel₂ succColSym 2 3

private theorem realize_cornerGuard {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (bRow bCol : Bool) (v : Fin 1 → p.Pos) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (cornerGuard (α := α) (Γ := Γ) bRow bCol).Realize v) ↔
      (if bRow then (v 0).row.val + 1 = p.rows else (v 0).row.val = 0) ∧
        (if bCol then (v 0).col.val + 1 = p.cols else (v 0).col.val = 0) := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  cases bRow <;> cases bCol <;>
    simp only [cornerGuard, Formula.realize_inf, realize_isTop, realize_isBottom,
      realize_isLeft, realize_isRight, Bool.false_eq_true, ↓reduceIte]

private theorem realize_horizEdgeGuard {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (bRow : Bool) (v : Fin 2 → p.Pos) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (horizEdgeGuard (α := α) (Γ := Γ) bRow).Realize v) ↔
      (if bRow then (v 0).row.val + 1 = p.rows else (v 0).row.val = 0) ∧
        (v 0).row = (v 1).row ∧ (v 0).col.val + 1 = (v 1).col.val := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  cases bRow <;>
    fo_simp [horizEdgeGuard, realize_isTop, realize_isBottom, relMap_succColSym]

private theorem realize_vertEdgeGuard {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (bCol : Bool) (v : Fin 2 → p.Pos) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (vertEdgeGuard (α := α) (Γ := Γ) bCol).Realize v) ↔
      (if bCol then (v 0).col.val + 1 = p.cols else (v 0).col.val = 0) ∧
        (v 0).row.val + 1 = (v 1).row.val ∧ (v 0).col = (v 1).col := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  cases bCol <;>
    fo_simp [vertEdgeGuard, realize_isLeft, realize_isRight, relMap_succRowSym]

private theorem realize_interiorGuard {p : Picture α} (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (v : Fin 4 → p.Pos) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R;
      (interiorGuard (α := α) (Γ := Γ)).Realize v) ↔
      (((v 0).row = (v 1).row ∧ (v 0).col.val + 1 = (v 1).col.val) ∧
        ((v 0).row.val + 1 = (v 2).row.val ∧ (v 0).col = (v 2).col)) ∧
        ((v 2).row = (v 3).row ∧ (v 2).col.val + 1 = (v 3).col.val) := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  fo_simp [interiorGuard, relMap_succColSym, relMap_succRowSym]

private theorem window_corner {q : Picture Γ} (bRow bCol : Bool) (x : q.Pos)
    (hr : if bRow then x.row.val + 1 = q.rows else x.row.val = 0)
    (hc : if bCol then x.col.val + 1 = q.cols else x.col.val = 0) :
    q.window ⟨if bRow then q.rows else 0, by cases bRow <;> simp⟩
      ⟨if bCol then q.cols else 0, by cases bCol <;> simp⟩ =
      cornerTile bRow bCol (q.entry x.row x.col) := by
  cases bRow <;> cases bCol <;> ext1 <;> simp only [cornerTile] <;> grind

private theorem window_horizEdge {q : Picture Γ} (bRow : Bool) (x₀ x₁ : q.Pos)
    (hr : if bRow then x₀.row.val + 1 = q.rows else x₀.row.val = 0)
    (hrow : x₀.row = x₁.row) (hcol : x₀.col.val + 1 = x₁.col.val) :
    q.window ⟨if bRow then q.rows else 0, by cases bRow <;> simp⟩
      ⟨x₁.col.val, by grind⟩ =
      horizEdgeTile bRow (q.entry x₀.row x₀.col) (q.entry x₁.row x₁.col) := by
  cases bRow <;> ext1 <;> simp only [horizEdgeTile] <;> grind

private theorem window_vertEdge {q : Picture Γ} (bCol : Bool) (x₀ x₁ : q.Pos)
    (hc : if bCol then x₀.col.val + 1 = q.cols else x₀.col.val = 0)
    (hrow : x₀.row.val + 1 = x₁.row.val) (hcol : x₀.col = x₁.col) :
    q.window ⟨x₁.row.val, by grind⟩
      ⟨if bCol then q.cols else 0, by cases bCol <;> simp⟩ =
      vertEdgeTile bCol (q.entry x₀.row x₀.col) (q.entry x₁.row x₁.col) := by
  cases bCol <;> ext1 <;> simp only [vertEdgeTile] <;> grind

private theorem window_interior {q : Picture Γ} (v : Fin 4 → q.Pos)
    (h01 : (v 0).row = (v 1).row ∧ (v 0).col.val + 1 = (v 1).col.val)
    (h02 : (v 0).row.val + 1 = (v 2).row.val ∧ (v 0).col = (v 2).col)
    (h23 : (v 2).row = (v 3).row ∧ (v 2).col.val + 1 = (v 3).col.val) :
    q.window ⟨(v 2).row.val, by grind⟩ ⟨(v 1).col.val, by grind⟩ =
      ⟨some (q.entry (v 0).row (v 0).col), some (q.entry (v 1).row (v 1).col),
       some (q.entry (v 2).row (v 2).col), some (q.entry (v 3).row (v 3).col)⟩ := by
  ext1 <;> grind

/-- Partition and projection constraints of `T.localMatrix`. -/
private noncomputable def localPartProj (T : TilingSystem α Γ) : (extLang α Γ).Sentence :=
  have := T.finite
  FO.closeAll (Fin 1)
    ((Formula.iSup fun γ : Γ => FO.rel₁ (varSym γ) 0) ⊓
      Formula.iInf fun γ₁ : Γ =>
        Formula.iInf fun γ₂ : {γ₂ : Γ // γ₂ ≠ γ₁} =>
          ∼(FO.rel₁ (varSym γ₁) 0 ⊓ FO.rel₁ (varSym γ₂.val) 0)) ⊓
    FO.closeAll (Fin 1)
      (Formula.iInf fun γ : Γ => FO.rel₁ (varSym γ) 0 ⟹ FO.rel₁ (labelSym (T.proj γ)) 0)

/-- The first-order sentence over `extLang α Γ` checking that unary predicates `(X_γ)_{γ : Γ}`
form a valid local `T.tiles`-tiling projecting onto the input picture via `T.proj`, on nonempty
pictures. -/
private noncomputable def localMatrix (T : TilingSystem α Γ) : (extLang α Γ).Sentence :=
  T.localPartProj ⊓
    (BoundedFormula.iInf fun b : Bool × Bool =>
      T.checkTile (cornerGuard b.1 b.2) fun g => cornerTile b.1 b.2 (g 0)) ⊓
    (BoundedFormula.iInf fun b : Bool =>
      T.checkTile (horizEdgeGuard b) fun g => horizEdgeTile b (g 0) (g 1)) ⊓
    (BoundedFormula.iInf fun b : Bool =>
      T.checkTile (vertEdgeGuard b) fun g => vertEdgeTile b (g 0) (g 1)) ⊓
    T.checkTile interiorGuard fun g =>
      ⟨some (g 0), some (g 1), some (g 2), some (g 3)⟩

open Classical in
/-- First-order matrix of `T.toESO`, including the empty-picture guard. -/
private noncomputable def toESOMatrix (T : TilingSystem α Γ) : (extLang α Γ).Sentence :=
  let nonemptySent : (extLang α Γ).Sentence := FO.closeEx (Fin 1) (FO.varEq 0 0)
  if Tile.allBorder ∈ T.tiles then
    ∼nonemptySent ⊔ (nonemptySent ⊓ T.localMatrix)
  else
    nonemptySent ⊓ T.localMatrix

open Classical in
/-- The monadic existential second-order sentence translating a tiling system `T` into EMSO
[GiammarresiRestivo1997, §8.2]. -/
noncomputable def toESO (T : TilingSystem α Γ) : ESO.Sentence (Picture.language α) where
  Var := Γ
  finite := T.finite
  arity := fun _ => 1
  matrix := T.toESOMatrix

theorem isMonadic_toESO (T : TilingSystem α Γ) : T.toESO.IsMonadic := fun _ => rfl

/-- Helper: a picture `q` over `Γ` projecting onto `p` induces a unary relation assignment
satisfying `T.localMatrix` whenever `q.IsLocal T.tiles`. -/
private theorem realize_localMatrix_of_local (T : TilingSystem α Γ) {q : Picture Γ}
    (hloc : q.IsLocal T.tiles) :
    let R : ∀ _ : Γ, Set (Fin 1 → (q.map T.proj).Pos) :=
      fun γ => {t | q.entry (t 0).row (t 0).col = γ}
    letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
    (q.map T.proj).Pos ⊨ T.localMatrix := by
  have := T.finite
  intro R
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  have hchk {k : ℕ} {guard : (extLang α Γ).Formula (Fin k)} {mkTile : (Fin k → Γ) → Tile Γ}
      (h : ∀ v : Fin k → (q.map T.proj).Pos, guard.Realize v →
        mkTile (fun i => q.entry (v i).row (v i).col) ∈ T.tiles) :
      (q.map T.proj).Pos ⊨ T.checkTile guard mkTile :=
    (T.realize_checkTile R _ _).2 fun v hv => ⟨_, h v hv, fun _ => rfl⟩
  let toQ (x : (q.map T.proj).Pos) : q.Pos := ⟨x.row, x.col⟩
  simp only [localMatrix, localPartProj, Sentence.realize_inf]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · fo_simp [relMap_varSym]
    exact fun v => ⟨⟨q.entry (v 0).row (v 0).col, rfl⟩,
      fun _ ⟨_, hne⟩ ⟨h1, h2⟩ => hne (h2.symm.trans h1)⟩
  · fo_simp [relMap_varSym, relMap_labelSym]
    exact fun _ _ h => congrArg T.proj h
  · exact BoundedFormula.realize_iInf.2 fun ⟨bR, bC⟩ => hchk fun v hv =>
      let ⟨hr, hc⟩ := (realize_cornerGuard R bR bC v).1 hv
      (window_corner bR bC (toQ (v 0)) hr hc).symm ▸ hloc _ _
  · exact BoundedFormula.realize_iInf.2 fun bR => hchk fun v hv =>
      let ⟨hr, hrow, hcol⟩ := (realize_horizEdgeGuard R bR v).1 hv
      (window_horizEdge bR (toQ (v 0)) (toQ (v 1)) hr hrow hcol).symm ▸ hloc _ _
  · exact BoundedFormula.realize_iInf.2 fun bC => hchk fun v hv =>
      let ⟨hc, hrow, hcol⟩ := (realize_vertEdgeGuard R bC v).1 hv
      (window_vertEdge bC (toQ (v 0)) (toQ (v 1)) hc hrow hcol).symm ▸ hloc _ _
  · exact hchk fun v hv =>
      let ⟨⟨h01, h02⟩, h23⟩ := (realize_interiorGuard R v).1 hv
      (window_interior (toQ ∘ v) h01 h02 h23).symm ▸ hloc _ _

private theorem exists_borderIdx {n : ℕ} (hn : 0 < n) {k : Fin (n + 1)}
    (hk : k.val = 0 ∨ k.val = n) :
    ∃ (b : Bool) (i : Fin n),
      k = ⟨if b then n else 0, by cases b <;> simp⟩ ∧
      (if b then i.val + 1 = n else i.val = 0) := by
  rcases hk with h0 | hn'
  · exact ⟨false, ⟨0, hn⟩, Fin.ext h0, rfl⟩
  · exact ⟨true, ⟨n - 1, by omega⟩, Fin.ext hn', by grind⟩

open Classical in
/-- Helper: any unary relation assignment satisfying `T.localMatrix` on a nonempty picture `p`
yields a valid local lift `q : Picture Γ` projecting to `p`. -/
private theorem mem_language_of_realize_localMatrix (T : TilingSystem α Γ) {p : Picture α}
    (hp : p.IsNonempty) (R : ∀ _ : Γ, Set (Fin 1 → p.Pos))
    (hmat : letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R; p.Pos ⊨ T.localMatrix) :
    p ∈ T.language := by
  have := T.finite
  let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
  simp only [localMatrix, localPartProj, Sentence.realize_inf] at hmat
  rcases hmat with ⟨⟨⟨⟨⟨hpart, hproj⟩, hC⟩, hHE⟩, hVE⟩, hI⟩
  fo_simp [relMap_varSym, relMap_labelSym] at hpart hproj
  let e : Fin p.rows → Fin p.cols → Γ := fun r c => (hpart fun _ => ⟨r, c⟩).1.choose
  have heR (x : p.Pos) (γ : Γ) (hγ : (![x] : Fin 1 → p.Pos) ∈ R γ) : e x.row x.col = γ :=
    by_contra fun hne => (hpart fun _ => x).2 (e x.row x.col) ⟨γ, Ne.symm hne⟩
      ⟨(hpart fun _ => x).1.choose_spec, hγ⟩
  have hchk {k : ℕ} {guard : (extLang α Γ).Formula (Fin k)} {mkTile : (Fin k → Γ) → Tile Γ}
      (hc : p.Pos ⊨ T.checkTile guard mkTile) (v : Fin k → p.Pos) (hg : guard.Realize v) :
      mkTile (fun i => e (v i).row (v i).col) ∈ T.tiles :=
    let ⟨g, hmem, hRg⟩ := (T.realize_checkTile R _ _).1 hc v hg
    (funext fun i => heR (v i) (g i) (hRg i) : (fun i => e (v i).row (v i).col) = g) ▸ hmem
  let q : Picture Γ := ⟨p.rows, p.cols, p.empty_iff, e⟩
  refine ⟨q, fun r c => ?_, Picture.ext rfl rfl fun r c =>
    (hproj (fun _ => ⟨r, c⟩) (e r c) (hpart fun _ => ⟨r, c⟩).1.choose_spec).symm⟩
  by_cases hrb : r.val = 0 ∨ r.val = p.rows
  · obtain ⟨bR, r0, hrEq, hr0⟩ := exists_borderIdx hp.1 hrb
    by_cases hcb : c.val = 0 ∨ c.val = p.cols
    · obtain ⟨bC, c0, hcEq, hc0⟩ := exists_borderIdx hp.2 hcb
      rw [hrEq, hcEq, window_corner (q := q) bR bC ⟨r0, c0⟩ hr0 hc0]
      exact hchk (BoundedFormula.realize_iInf.1 hC (bR, bC)) (fun _ => ⟨r0, c0⟩)
        ((realize_cornerGuard R bR bC _).2 ⟨hr0, hc0⟩)
    · have hc1 : c.val - 1 + 1 = c.val := by omega
      rw [hrEq, show q.window _ c = _ from window_horizEdge (q := q) bR
        ⟨r0, ⟨c.val - 1, by grind⟩⟩ ⟨r0, ⟨c.val, by grind⟩⟩ hr0 rfl hc1]
      exact hchk (BoundedFormula.realize_iInf.1 hHE bR)
        ![⟨r0, ⟨c.val - 1, by grind⟩⟩, ⟨r0, ⟨c.val, by grind⟩⟩]
        ((realize_horizEdgeGuard R bR _).2 ⟨hr0, rfl, hc1⟩)
  · have hr1 : r.val - 1 + 1 = r.val := by omega
    by_cases hcb : c.val = 0 ∨ c.val = p.cols
    · obtain ⟨bC, c0, hcEq, hc0⟩ := exists_borderIdx hp.2 hcb
      rw [hcEq, show q.window r _ = _ from window_vertEdge (q := q) bC
        ⟨⟨r.val - 1, by grind⟩, c0⟩ ⟨⟨r.val, by grind⟩, c0⟩ hc0 hr1 rfl]
      exact hchk (BoundedFormula.realize_iInf.1 hVE bC)
        ![⟨⟨r.val - 1, by grind⟩, c0⟩, ⟨⟨r.val, by grind⟩, c0⟩]
        ((realize_vertEdgeGuard R bC _).2 ⟨hc0, hr1, rfl⟩)
    · have hc1 : c.val - 1 + 1 = c.val := by omega
      let v : Fin 4 → p.Pos := ![⟨⟨r.val - 1, by grind⟩, ⟨c.val - 1, by grind⟩⟩,
        ⟨⟨r.val - 1, by grind⟩, ⟨c.val, by grind⟩⟩,
        ⟨⟨r.val, by grind⟩, ⟨c.val - 1, by grind⟩⟩, ⟨⟨r.val, by grind⟩, ⟨c.val, by grind⟩⟩]
      exact (window_interior (q := q) (fun i => ⟨(v i).row, (v i).col⟩)
        ⟨rfl, hc1⟩ ⟨hr1, rfl⟩ ⟨rfl, hc1⟩).symm ▸
        hchk hI v ((realize_interiorGuard R v).2 ⟨⟨⟨rfl, hc1⟩, ⟨hr1, rfl⟩⟩, ⟨rfl, hc1⟩⟩)

/-- `T.toESO` holds on `p.Pos` if and only if `p ∈ T.language`. -/
theorem realize_toESO (T : TilingSystem α Γ) (p : Picture α) :
    T.toESO.Realize p.Pos ↔ p ∈ T.language := by
  have hne : (∃ _ : Fin 1 → p.Pos, True) ↔ p.IsNonempty :=
    ⟨fun ⟨f, _⟩ => (nonempty_pos_iff p).1 ⟨f 0⟩,
      fun h => let ⟨x⟩ := (nonempty_pos_iff p).2 h; ⟨fun _ => x, trivial⟩⟩
  have hmat (R : ∀ _ : Γ, Set (Fin 1 → p.Pos)) :
      (letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R; p.Pos ⊨ T.toESOMatrix) ↔
        (Tile.allBorder ∈ T.tiles ∧ ¬ p.IsNonempty) ∨ (p.IsNonempty ∧
          letI := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
          p.Pos ⊨ T.localMatrix) := by
    let _ := ESO.varLanguage.structure (arity := fun _ : Γ => 1) R
    dsimp only [toESOMatrix]
    split_ifs with hall <;>
      simp only [Sentence.realize_sup, Sentence.realize_not, Sentence.realize_inf,
        FO.realize_closeEx, FO.realize_varEq, hne, hall, true_and, false_and, false_or]
  dsimp only [toESO, ESO.Sentence.Realize]
  simp_rw [hmat]
  by_cases hp : p.IsNonempty
  · simp only [hp, not_true_eq_false, and_false, true_and, false_or]
    refine ⟨fun ⟨R, hR⟩ => T.mem_language_of_realize_localMatrix hp R hR, ?_⟩
    rintro ⟨q, hloc, rfl⟩
    exact ⟨_, T.realize_localMatrix_of_local hloc⟩
  · obtain rfl := not_isNonempty_iff_eq_empty.1 hp
    rw [T.mem_language_empty]
    simp only [not_isNonempty_empty, not_false_eq_true, and_true, false_and, or_false]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => ∅, h⟩⟩

end ToESO

end TilingSystem

/-- **Tiling-recognizable picture languages are existential MSO-definable** (`REC ⊆ EMSO`, first
direction of [GiammarresiRestivo1997, Theorem 8.2]). Note that finiteness of the external alphabet
`Σ` is not needed for this direction. -/
theorem IsRecognizable.emsoDefinable {L : Set (Picture α)} (hL : IsRecognizable L) :
    EMSODefinable L := by
  obtain ⟨Γ, T, rfl⟩ := hL
  exact ⟨T.toESO, T.isMonadic_toESO, fun p => (T.realize_toESO p).symm⟩

end Cslib.Picture

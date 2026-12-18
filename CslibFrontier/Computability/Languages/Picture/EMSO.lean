/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Picture.Logic
import CslibFrontier.Logics.FirstOrder.Basic
import CslibFrontier.Logics.FirstOrder.Locality.ThresholdHanf

/-!
# Tiling-recognizable picture languages equal existential MSO (`REC = EMSO`)

This module completes the proof of the Giammarresi–Restivo–Seibert–Thomas theorem
[GiammarresiRestivo1997, §8.2, Theorem 8.2], [GiammarresiRestivoSeibertThomas1996]: over a finite
alphabet `Σ`, a picture language `L : Set (Picture Σ)` is recognizable by a tiling system (`REC`)
if and only if it is definable in existential monadic second-order logic (`EMSO`) over the picture
signature `{S₁, S₂, (P_a)_{a ∈ Σ}}`.

The `REC ⊆ EMSO` translation lives in `CslibFrontier.Computability.Languages.Picture.Logic`. This
module proves the converse `EMSO ⊆ REC` in three modular steps:

1. **Monadic ESO to first-order over an expanded alphabet:** given a monadic ESO sentence
   `Φ : ESO.Sentence (Picture.language Σ)`, each interpretation of its finitely many unary relation
   variables `Φ.Var` is folded into the expanded finite alphabet `Σ × (Φ.Var → Bool)`, and
   `Φ.matrix` translates to a pure first-order sentence `ψ` over `Picture.language (Σ × (Φ.Var →
   Bool))` whose language projects along `Prod.fst` onto the language of `Φ`.
2. **Threshold Hanf locality on finite rectangles:** for a first-order sentence `ψ` of quantifier
   rank `n`, set radius `R = (3 ^ n - 1) / 2`, ball bound `B = (2 * R + 1) ^ 2`, and threshold
   `t = n * B + 1`. Two positions with identical `(2 * R + 1) × (2 * R + 1)` bordered square views
   have isomorphic radius-`R` Gaifman neighborhoods. Hence, by
   `Cslib.Logic.FO.Locality.ThresholdHanf.realize_sentence_iff`, satisfaction of `ψ` on a nonempty
   picture depends solely on its threshold-`t` window-count profile.
3. **Local window propagation and 2D prefix-sum tiling system:** a finite tiling system annotates
   each grid cell with its `(2 * R + 1) × (2 * R + 1)` view, its left-to-right row prefix profile,
   and its top-to-bottom rectangular prefix profile (using capped addition `min (a + b) t`). All
   propagation and border checks are local `2 × 2` tile constraints, and the bottom-right corner
   tile checks whether the resulting total profile belongs to the accepting profiles of `ψ`.
   The unique empty picture `Picture.empty Σ` is handled cleanly via
   `Picture.IsRecognizable.of_tilingOnNonempty`.

Both translations are exercised at the end of the file on the concrete language of nonempty Boolean
chessboard pictures with top-left `true` (with `0 × 0`, `1 × 1`, positive `2 × 2`, and negative
`2 × 2` witnesses) and on the singleton empty-picture language `{Picture.empty Bool}`.

## Main results

* `Cslib.Picture.FODefinable.isRecognizable`: every first-order definable picture language over a
  finite alphabet is tiling-recognizable.
* `Cslib.Picture.EMSODefinable.isRecognizable`: every existential MSO-definable picture language
  over a finite alphabet is tiling-recognizable (`EMSO ⊆ REC`).
* `Cslib.Picture.isRecognizable_iff_emsoDefinable`: **Giammarresi–Restivo–Seibert–Thomas
  theorem (`REC = EMSO`)** ([GiammarresiRestivo1997, §8.2, Theorem 8.2]).

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997], §8.2,
  Theorem 8.2
* [D. Giammarresi, A. Restivo, S. Seibert, and W. Thomas, *Monadic Second-Order Logic over
  Rectangular Pictures and Recognizability by Tiling Systems*][GiammarresiRestivoSeibertThomas1996]
-/

public section

universe u

open FirstOrder Language Structure Cslib.Logic

namespace Cslib.Picture

/-! ### Step 1: Translating monadic ESO to FO over an expanded alphabet -/

section ExpandMonadic

variable {α : Type u}

/-- Relabel terms from `(Picture.language α).sum (ESO.varLanguage arity)` into
`Picture.language (α × (ι → Bool))` (both languages are relational, so every term is a variable). -/
private def expandTerm {ι : Type} {arity : ι → ℕ} {β : Type*} :
    ((Picture.language α).sum (ESO.varLanguage arity)).Term β →
      (Picture.language (α × (ι → Bool))).Term β
  | .var v => .var v
  | .func f _ => match f with
    | .inl f => PEmpty.elim f
    | .inr f => Empty.elim f

private theorem realize_expandTerm {ι : Type} {arity : ι → ℕ} {p : Picture (α × (ι → Bool))}
    (R : ∀ i : ι, Set (Fin (arity i) → (p.map Prod.fst).Pos)) {k : ℕ}
    (xs : Fin k → (p.map Prod.fst).Pos)
    (t : ((Picture.language α).sum (ESO.varLanguage arity)).Term (Empty ⊕ Fin k)) :
    letI := ESO.varLanguage.structure R
    (expandTerm t).realize
      (Sum.elim default ((fun x : (p.map Prod.fst).Pos => (⟨x.row, x.col⟩ : p.Pos)) ∘ xs)) =
      ⟨(t.realize (Sum.elim default xs)).row, (t.realize (Sum.elim default xs)).col⟩ := by
  cases t with
  | var v => cases v with
    | inl e => exact Empty.elim e
    | inr j => rfl
  | func f _ => cases f with
    | inl f => exact PEmpty.elim f
    | inr f => exact Empty.elim f

open Classical in
/-- Translate a first-order formula over `(Picture.language α).sum (ESO.varLanguage Φ.arity)`
(for a monadic `Φ`) into a first-order formula over `Picture.language (α × (Φ.Var → Bool))`. -/
private noncomputable def expandFormula [Finite α] {Φ : ESO.Sentence (Picture.language α)}
    (hmon : Φ.IsMonadic) :
    {k : ℕ} → ((Picture.language α).sum (ESO.varLanguage Φ.arity)).BoundedFormula Empty k →
      (Picture.language (α × (Φ.Var → Bool))).BoundedFormula Empty k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (expandTerm t₁) (expandTerm t₂)
  | _, .rel r ts =>
    match r with
    | .inl (.label a) =>
      BoundedFormula.iSup fun f : Φ.Var → Bool =>
        .rel (.label (a, f)) fun i => expandTerm (ts i)
    | .inl .succRow => .rel .succRow fun i => expandTerm (ts i)
    | .inl .succCol => .rel .succCol fun i => expandTerm (ts i)
    | .inr ⟨v, hv⟩ =>
      have hpos : 0 < _ := by rw [← hv, hmon v]; omega
      BoundedFormula.iSup fun af : {af : α × (Φ.Var → Bool) // af.2 v = true} =>
        .rel (.label af.val) fun _ => expandTerm (ts ⟨0, hpos⟩)
  | _, .imp φ ψ => .imp (expandFormula hmon φ) (expandFormula hmon ψ)
  | _, .all φ => .all (expandFormula hmon φ)

private theorem realize_expandFormula [Finite α] {Φ : ESO.Sentence (Picture.language α)}
    (hmon : Φ.IsMonadic) (q : Picture (α × (Φ.Var → Bool))) :
    let p := q.map Prod.fst
    let R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → p.Pos) := fun i =>
      {t | (q.entry (t ⟨0, by rw [hmon i]; omega⟩).row (t ⟨0, by rw [hmon i]; omega⟩).col).2 i =
        true}
    let posMap : p.Pos → q.Pos := fun x => ⟨x.row, x.col⟩
    ∀ {k : ℕ} (φ : ((Picture.language α).sum (ESO.varLanguage Φ.arity)).BoundedFormula Empty k)
      (xs : Fin k → p.Pos),
      (expandFormula hmon φ).Realize default (posMap ∘ xs) ↔
        (letI := ESO.varLanguage.structure R; φ.Realize default xs) := by
  intro p R posMap k φ
  induction φ with
  | falsum => intro xs; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs
    let _ := ESO.varLanguage.structure R
    simp only [expandFormula, BoundedFormula.Realize, posMap]
    rw [realize_expandTerm R xs, realize_expandTerm R xs]
    exact ⟨fun h => Pos.ext (congrArg (fun z : q.Pos => z.row) h)
      (congrArg (fun z : q.Pos => z.col) h), fun h => by rw [h]⟩
  | @rel k l r ts =>
    intro xs
    let _ := ESO.varLanguage.structure R
    cases r with
    | inl r =>
      cases r with
      | label a =>
        simp only [expandFormula, BoundedFormula.realize_iSup, BoundedFormula.Realize,
          relMap_label, posMap]
        rw [realize_expandTerm R xs]
        exact ⟨fun ⟨_, hf⟩ => congrArg Prod.fst hf, fun h => ⟨_, Prod.ext h rfl⟩⟩
      | succRow =>
        simp only [expandFormula, BoundedFormula.Realize, relMap_succRow, posMap]
        rw [realize_expandTerm R xs, realize_expandTerm R xs]
        rfl
      | succCol =>
        simp only [expandFormula, BoundedFormula.Realize, relMap_succCol, posMap]
        rw [realize_expandTerm R xs, realize_expandTerm R xs]
        rfl
    | inr r =>
      rcases r with ⟨v, hv⟩
      have hpos : 0 < l := by rw [← hv, hmon v]; omega
      simp only [expandFormula, BoundedFormula.realize_iSup, BoundedFormula.Realize,
        relMap_label, posMap, Subtype.exists]
      rw [realize_expandTerm R xs]
      exact ⟨fun ⟨_, haf, heq⟩ => (congrArg (fun af : α × (Φ.Var → Bool) => af.2 v) heq).trans haf,
        fun h => ⟨_, h, rfl⟩⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    let _ := ESO.varLanguage.structure R
    simp only [expandFormula, BoundedFormula.realize_imp, ih₁ xs, ih₂ xs]
  | all φ ih =>
    intro xs
    let _ := ESO.varLanguage.structure R
    simp only [expandFormula, BoundedFormula.realize_all]
    refine ⟨fun h x => ?_, fun h y => ?_⟩
    · have hx := h (posMap x)
      rw [← Fin.comp_snoc] at hx
      exact (ih (Fin.snoc xs x)).1 hx
    · let x : p.Pos := ⟨y.row, y.col⟩
      rw [show y = posMap x from rfl, ← Fin.comp_snoc]
      exact (ih (Fin.snoc xs x)).2 (h x)

/-- Every monadic ESO sentence over `Picture.language α` is the `Prod.fst`-projection of a
first-order sentence over `Picture.language (α × (Φ.Var → Bool))`. -/
private theorem exists_foSentence_map_fst [Finite α] (Φ : ESO.Sentence (Picture.language α))
    (hmon : Φ.IsMonadic) :
    ∃ ψ : (Picture.language (α × (Φ.Var → Bool))).Sentence,
      ∀ p : Picture α, Φ.Realize p.Pos ↔
        ∃ q : Picture (α × (Φ.Var → Bool)), q.Pos ⊨ ψ ∧ q.map Prod.fst = p := by
  refine ⟨expandFormula hmon Φ.matrix, fun p => ?_⟩
  constructor
  · rintro ⟨R, hR⟩
    classical
    cases p with
    | mk rows cols hempty entry =>
      let q : Picture (α × (Φ.Var → Bool)) :=
        ⟨rows, cols, hempty, fun r c =>
          (entry r c, fun v => decide
            ((fun _ : Fin (Φ.arity v) => (⟨r, c⟩ : (Picture.mk rows cols hempty entry).Pos)) ∈
              R v))⟩
      refine ⟨q, ?_, rfl⟩
      have hEqR : (fun i : Φ.Var => {t : Fin (Φ.arity i) → (q.map Prod.fst).Pos |
          (q.entry (t ⟨0, by rw [hmon i]; omega⟩).row
            (t ⟨0, by rw [hmon i]; omega⟩).col).2 i = true}) = R := by
        funext i
        ext t
        have hsub : Subsingleton (Fin (Φ.arity i)) := by rw [hmon i]; infer_instance
        have ht : t = fun _ => t ⟨0, by rw [hmon i]; omega⟩ := funext fun j =>
          congrArg t (Subsingleton.elim j _)
        conv_rhs => rw [ht]
        simp only [Set.mem_ofPred_eq, q, decide_eq_true_eq]
        rfl
      have hmain := realize_expandFormula hmon q Φ.matrix Fin.elim0
      rw [Subsingleton.elim ((fun x : (q.map Prod.fst).Pos => (⟨x.row, x.col⟩ : q.Pos)) ∘ Fin.elim0)
        Fin.elim0] at hmain
      exact hmain.2 (hEqR.symm ▸ hR)
  · rintro ⟨q, hq, rfl⟩
    have hmain := realize_expandFormula hmon q Φ.matrix Fin.elim0
    rw [Subsingleton.elim ((fun x : (q.map Prod.fst).Pos => (⟨x.row, x.col⟩ : q.Pos)) ∘ Fin.elim0)
      Fin.elim0] at hmain
    exact ⟨_, hmain.1 hq⟩

end ExpandMonadic

/-! ### Step 2: Radius-`R` square views, `NbhdIso`, and threshold profiles -/

section ViewsAndProfiles

variable {α : Type u}

/-- A `(2 * R + 1) × (2 * R + 1)` bordered square view centered at `(R, R)`. -/
private abbrev Window (α : Type u) (R : ℕ) : Type u :=
  Fin (2 * R + 1) → Fin (2 * R + 1) → Option α

/-- The `(2 * R + 1) × (2 * R + 1)` bordered view around position `x` in `p`: entry `(dr, dc)`
reads `(x.row + dr - R, x.col + dc - R)` when in bounds, and `none` (`#`) outside the picture. -/
private def view (p : Picture α) (R : ℕ) (x : p.Pos) : Window α R :=
  fun dr dc =>
    if h : R ≤ x.row.val + dr.val ∧ x.row.val + dr.val < p.rows + R ∧
        R ≤ x.col.val + dc.val ∧ x.col.val + dc.val < p.cols + R then
      some (p.entry ⟨x.row.val + dr.val - R, by omega⟩ ⟨x.col.val + dc.val - R, by omega⟩)
    else
      none

@[local grind =]
private theorem view_of_mem (p : Picture α) (R : ℕ) (x : p.Pos) (dr dc : Fin (2 * R + 1))
    (hr1 : R ≤ x.row.val + dr.val) (hr2 : x.row.val + dr.val < p.rows + R)
    (hc1 : R ≤ x.col.val + dc.val) (hc2 : x.col.val + dc.val < p.cols + R) :
    view p R x dr dc =
      some (p.entry ⟨x.row.val + dr.val - R, by omega⟩ ⟨x.col.val + dc.val - R, by omega⟩) := by
  simp [view, hr1, hr2, hc1, hc2]

private theorem view_eq_none_iff (p : Picture α) (R : ℕ) (x : p.Pos) (dr dc : Fin (2 * R + 1)) :
    view p R x dr dc = none ↔
      ¬ (R ≤ x.row.val + dr.val ∧ x.row.val + dr.val < p.rows + R ∧
         R ≤ x.col.val + dc.val ∧ x.col.val + dc.val < p.cols + R) := by
  unfold view
  split_ifs <;> simp_all

local grind_pattern view_eq_none_iff => view p R x dr dc

private theorem view_center (p : Picture α) (R : ℕ) (x : p.Pos) :
    view p R x ⟨R, by omega⟩ ⟨R, by omega⟩ = some (p.entry x.row x.col) := by
  grind

private theorem view_top_none (p : Picture α) (R : ℕ) (x : p.Pos) (hx : x.row.val = 0)
    (dr dc : Fin (2 * R + 1)) (hdr : dr.val < R) : view p R x dr dc = none := by
  grind

private theorem view_bottom_none (p : Picture α) (R : ℕ) (x : p.Pos) (hx : x.row.val + 1 = p.rows)
    (dr dc : Fin (2 * R + 1)) (hdr : R < dr.val) : view p R x dr dc = none := by
  grind

private theorem view_left_none (p : Picture α) (R : ℕ) (x : p.Pos) (hx : x.col.val = 0)
    (dr dc : Fin (2 * R + 1)) (hdc : dc.val < R) : view p R x dr dc = none := by
  grind

private theorem view_right_none (p : Picture α) (R : ℕ) (x : p.Pos) (hx : x.col.val + 1 = p.cols)
    (dr dc : Fin (2 * R + 1)) (hdc : R < dc.val) : view p R x dr dc = none := by
  grind

private theorem view_shift_row (p : Picture α) (R : ℕ) {x₁ x₂ : p.Pos}
    (hr : x₁.row.val + 1 = x₂.row.val) (hc : x₁.col = x₂.col)
    (dr : Fin (2 * R)) (dc : Fin (2 * R + 1)) :
    view p R x₁ ⟨dr.val + 1, by omega⟩ dc = view p R x₂ ⟨dr.val, by omega⟩ dc := by
  by_cases h : R ≤ x₁.row.val + (dr.val + 1) ∧ x₁.row.val + (dr.val + 1) < p.rows + R ∧
      R ≤ x₁.col.val + dc.val ∧ x₁.col.val + dc.val < p.cols + R <;> grind

private theorem view_shift_col (p : Picture α) (R : ℕ) {x₁ x₂ : p.Pos}
    (hr : x₁.row = x₂.row) (hc : x₁.col.val + 1 = x₂.col.val)
    (dr : Fin (2 * R + 1)) (dc : Fin (2 * R)) :
    view p R x₁ dr ⟨dc.val + 1, by omega⟩ = view p R x₂ dr ⟨dc.val, by omega⟩ := by
  by_cases h : R ≤ x₁.row.val + dr.val ∧ x₁.row.val + dr.val < p.rows + R ∧
      R ≤ x₁.col.val + (dc.val + 1) ∧ x₁.col.val + (dc.val + 1) < p.cols + R <;> grind

/-- Translating a position `u` within Manhattan distance `R` of `x₁` across equal radius-`R` views
gives a corresponding position `w` in `p₂` with matching relative offset and label. -/
private theorem exists_shiftPos {p₁ p₂ : Picture α} {R : ℕ} {x₁ : p₁.Pos} {x₂ : p₂.Pos}
    (hv : view p₁ R x₁ = view p₂ R x₂) (u : p₁.Pos) (hman : manhattan x₁ u ≤ R) :
    ∃ w : p₂.Pos,
      w.row.val + x₁.row.val = x₂.row.val + u.row.val ∧
      w.col.val + x₁.col.val = x₂.col.val + u.col.val ∧
      p₁.entry u.row u.col = p₂.entry w.row w.col := by
  simp only [manhattan] at hman
  have hdr : u.row.val + R - x₁.row.val < 2 * R + 1 := by omega
  have hdc : u.col.val + R - x₁.col.val < 2 * R + 1 := by omega
  have heq := congrFun (congrFun hv ⟨u.row.val + R - x₁.row.val, hdr⟩)
    ⟨u.col.val + R - x₁.col.val, hdc⟩
  have hv1 : view p₁ R x₁ ⟨u.row.val + R - x₁.row.val, hdr⟩
      ⟨u.col.val + R - x₁.col.val, hdc⟩ = some (p₁.entry u.row u.col) := by grind
  exact ⟨⟨⟨x₂.row.val + (u.row.val + R - x₁.row.val) - R, by grind⟩,
    ⟨x₂.col.val + (u.col.val + R - x₁.col.val) - R, by grind⟩⟩,
    by grind, by grind, by grind⟩

/-- Equal radius-`R` square views imply isomorphic radius-`R` Gaifman neighborhoods. -/
private theorem nbhdIso_of_view_eq {p₁ p₂ : Picture α} {R : ℕ} {x₁ : p₁.Pos} {x₂ : p₂.Pos}
    (hv : view p₁ R x₁ = view p₂ R x₂) :
    FO.Locality.NbhdIso (Picture.language α) R (fun _ : Fin 1 => x₁) (fun _ : Fin 1 => x₂) := by
  classical
  let h : p₁.Pos → p₂.Pos := fun u =>
    if hu : manhattan x₁ u ≤ R then (exists_shiftPos hv u hu).choose else x₂
  have hspec (u : p₁.Pos) (hu : manhattan x₁ u ≤ R) :
      (h u).row.val + x₁.row.val = x₂.row.val + u.row.val ∧
      (h u).col.val + x₁.col.val = x₂.col.val + u.col.val ∧
      p₁.entry u.row u.col = p₂.entry (h u).row (h u).col := by
    simp only [h, hu, ↓reduceDIte]
    exact (exists_shiftPos hv u hu).choose_spec
  have hmem {p : Picture α} (x u : p.Pos) :
      u ∈ FO.Locality.ball (Picture.language α) (fun _ : Fin 1 => x) R ↔ manhattan x u ≤ R := by
    rw [FO.Locality.mem_ball_const, edist_eq_manhattan]
    exact_mod_cast Iff.rfl
  refine FO.Locality.nbhdIso_iff.2 ⟨h, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro u hu
    have hm := (hmem x₁ u).1 hu
    obtain ⟨hr, hc, _⟩ := hspec u hm
    rw [hmem]; simp only [manhattan] at hm ⊢; omega
  · intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨hr₁, hc₁, _⟩ := hspec u₁ ((hmem x₁ u₁).1 hu₁)
    obtain ⟨hr₂, hc₂, _⟩ := hspec u₂ ((hmem x₁ u₂).1 hu₂)
    exact Pos.ext (Fin.ext (by grind)) (Fin.ext (by grind))
  · intro w hw
    have hm := (hmem x₂ w).1 hw
    obtain ⟨u, hr, hc, _⟩ := exists_shiftPos hv.symm w hm
    have hum : manhattan x₁ u ≤ R := by simp only [manhattan] at hm ⊢; omega
    obtain ⟨hr', hc', _⟩ := hspec u hum
    exact ⟨u, (hmem x₁ u).2 hum, Pos.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  · intro _
    obtain ⟨hr, hc, _⟩ := hspec x₁ (by simp [manhattan])
    exact Pos.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro l rel t ht
    cases rel with
    | label a =>
      obtain ⟨_, _, he⟩ := hspec (t 0) ((hmem x₁ (t 0)).1 (ht 0))
      simp only [relMap_label, Function.comp_apply, ← he]
    | succRow =>
      obtain ⟨_, _, _⟩ := hspec (t 0) ((hmem x₁ (t 0)).1 (ht 0))
      obtain ⟨_, _, _⟩ := hspec (t 1) ((hmem x₁ (t 1)).1 (ht 1))
      grind
    | succCol =>
      obtain ⟨_, _, _⟩ := hspec (t 0) ((hmem x₁ (t 0)).1 (ht 0))
      obtain ⟨_, _, _⟩ := hspec (t 1) ((hmem x₁ (t 1)).1 (ht 1))
      grind

/-- Threshold-`t` count profile of radius-`R` square views over alphabet `α`. -/
private abbrev Profile (α : Type u) (R t : ℕ) : Type u :=
  Window α R → Fin (t + 1)

/-- The threshold-`t` window-count profile of a picture `p`: for each radius-`R` square view `w`,
records `min (#{x : p.Pos | view p R x = w}) t`. -/
private noncomputable def profile (p : Picture α) (R t : ℕ) : Profile α R t :=
  fun w => ⟨min ({x : p.Pos | view p R x = w}.ncard) t, by omega⟩

/-- Threshold Hanf invariance for pictures: satisfaction of a first-order sentence `ψ` of
quantifier rank `n` on a nonempty picture depends only on its threshold-`t` radius-`R` window
profile, where `R = (3 ^ n - 1) / 2` and `t = n * (2 * R + 1) ^ 2 + 1`. -/
private theorem realize_sentence_iff_of_profile_eq
    (ψ : (Picture.language α).Sentence) {p₁ p₂ : Picture α} (hp₁ : p₁.IsNonempty)
    (hprof : profile p₁ ((3 ^ FO.quantifierRank ψ - 1) / 2)
        (FO.quantifierRank ψ * (2 * ((3 ^ FO.quantifierRank ψ - 1) / 2) + 1) ^ 2 + 1) =
      profile p₂ ((3 ^ FO.quantifierRank ψ - 1) / 2)
        (FO.quantifierRank ψ * (2 * ((3 ^ FO.quantifierRank ψ - 1) / 2) + 1) ^ 2 + 1)) :
    p₁.Pos ⊨ ψ ↔ p₂.Pos ⊨ ψ := by
  have : Nonempty p₁.Pos := (nonempty_pos_iff p₁).2 hp₁
  set n := FO.quantifierRank ψ
  set R := (3 ^ n - 1) / 2
  exact (FO.Locality.ThresholdHanf.of_refinement (view p₁ R) (view p₂ R)
    (fun _ _ => nbhdIso_of_view_eq)
    (fun w => by simpa [profile] using congrArg Fin.val (congrFun hprof w))).realize_sentence_iff
    (fun x => ncard_ball_le p₁ x R) (by omega) le_rfl

end ViewsAndProfiles

/-! ### Step 3: Window-propagation and 2D prefix-sum tiling system (`FO ⊆ REC`) -/

section FOToRec

variable {α : Type u}

/-- Local cell annotation carrying the input letter, its radius-`R` square view, the left-to-right
row prefix profile, and the top-to-bottom rectangular prefix profile. -/
private structure Annot (α : Type u) (R t : ℕ) where
  letter : α
  cellView : Window α R
  rowSum : Profile α R t
  totSum : Profile α R t

private def Annot.equivProd (α : Type u) (R t : ℕ) :
    Annot α R t ≃ α × Window α R × Profile α R t × Profile α R t where
  toFun a := (a.letter, a.cellView, a.rowSum, a.totSum)
  invFun
    | (l, v, r, t) => ⟨l, v, r, t⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance [Finite α] (R t : ℕ) : Finite (Annot α R t) :=
  Finite.of_equiv _ (Annot.equivProd α R t).symm

/-- Pointwise capped addition on threshold-`t` profiles. -/
private def capAdd (t : ℕ) {R : ℕ} (μ₁ μ₂ : Profile α R t) : Profile α R t :=
  fun w => ⟨min ((μ₁ w).val + (μ₂ w).val) t, by omega⟩

open Classical in
/-- Singleton profile assigning count `min 1 t` to view `v` and `0` to all other views. -/
private noncomputable def unitProfile (R t : ℕ) (v : Window α R) : Profile α R t :=
  fun w => ⟨min (if v = w then 1 else 0) t, by omega⟩

/-- Running row prefix profile: counts occurrences of each view in row `r`, columns `0 .. c`. -/
private noncomputable def rowPrefixProfile (p : Picture α) (R t : ℕ)
    (r : Fin p.rows) (c : Fin p.cols) : Profile α R t :=
  fun w => ⟨min ({j : Fin p.cols | j.val ≤ c.val ∧ view p R ⟨r, j⟩ = w}.ncard) t, by omega⟩

/-- Running rectangular prefix profile: counts occurrences of each view in rows `0 .. r` and
columns `0 .. c`. -/
private noncomputable def rectPrefixProfile (p : Picture α) (R t : ℕ)
    (r : Fin p.rows) (c : Fin p.cols) : Profile α R t :=
  fun w =>
    ⟨min ({x : p.Pos | x.row.val ≤ r.val ∧ x.col.val ≤ c.val ∧ view p R x = w}.ncard) t, by omega⟩

private theorem ncard_fin_eq {n k : ℕ} (hk : k < n) (P : Fin n → Prop) [Decidable (P ⟨k, hk⟩)] :
    {j : Fin n | j.val = k ∧ P j}.ncard = if P ⟨k, hk⟩ then 1 else 0 := by
  by_cases hP : P ⟨k, hk⟩
  · simp only [hP, ↓reduceIte]
    have hset : {j : Fin n | j.val = k ∧ P j} = {⟨k, hk⟩} :=
      Set.ext fun j => ⟨fun ⟨hj, _⟩ => Fin.ext hj, fun hj => hj ▸ ⟨rfl, hP⟩⟩
    rw [hset, Set.ncard_singleton]
  · simp only [hP, ↓reduceIte]
    have hset : {j : Fin n | j.val = k ∧ P j} = ∅ :=
      Set.ext fun j => ⟨fun ⟨hj, hjP⟩ => hP ((Fin.ext hj : j = ⟨k, hk⟩) ▸ hjP), False.elim⟩
    rw [hset, Set.ncard_empty]

private theorem ncard_pos_row_eq {p : Picture α} (r : ℕ) (hr : r < p.rows)
    (Q : p.Pos → Prop) :
    {x : p.Pos | x.row.val = r ∧ Q x}.ncard = {j : Fin p.cols | Q ⟨⟨r, hr⟩, j⟩}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx1, hx2⟩ => ⟨x.col, by
        have hx' : x = ⟨⟨r, hr⟩, x.col⟩ := Pos.ext (Fin.ext hx1) rfl
        exact hx' ▸ hx2⟩
      invFun := fun ⟨j, hj⟩ => ⟨⟨⟨r, hr⟩, j⟩, rfl, hj⟩
      left_inv := fun ⟨x, hx1, _⟩ => Subtype.ext (Pos.ext (Fin.ext hx1.symm) rfl)
      right_inv := fun ⟨_, _⟩ => rfl }

private theorem ncard_split_le {β : Type*} [Finite β] (f : β → ℕ) (P : β → Prop) (k : ℕ) :
    {x : β | f x ≤ k + 1 ∧ P x}.ncard =
      {x : β | f x ≤ k ∧ P x}.ncard + {x : β | f x = k + 1 ∧ P x}.ncard := by
  have hunion : {x : β | f x ≤ k + 1 ∧ P x} =
      {x : β | f x ≤ k ∧ P x} ∪ {x : β | f x = k + 1 ∧ P x} :=
    Set.ext fun x => by simp only [Set.mem_ofPred_eq, Set.mem_union]; grind
  have hdisj : Disjoint {x : β | f x ≤ k ∧ P x} {x : β | f x = k + 1 ∧ P x} :=
    Set.disjoint_left.2 fun x h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]

private theorem rowPrefixProfile_zero (p : Picture α) (R t : ℕ)
    (r : Fin p.rows) (hc : 0 < p.cols) :
    rowPrefixProfile p R t r ⟨0, hc⟩ = unitProfile R t (view p R ⟨r, ⟨0, hc⟩⟩) := by
  classical
  funext w
  apply Fin.ext
  have hset : {j : Fin p.cols | j.val ≤ 0 ∧ view p R ⟨r, j⟩ = w} =
      {j : Fin p.cols | j.val = 0 ∧ view p R ⟨r, j⟩ = w} := by
    ext j; simp only [Set.mem_ofPred_eq]; grind
  simp only [rowPrefixProfile, unitProfile, hset, ncard_fin_eq hc]

private theorem rowPrefixProfile_succ (p : Picture α) (R t : ℕ)
    (r : Fin p.rows) (c : ℕ) (hc : c + 1 < p.cols) :
    rowPrefixProfile p R t r ⟨c + 1, hc⟩ =
      capAdd t (rowPrefixProfile p R t r ⟨c, by omega⟩)
        (unitProfile R t (view p R ⟨r, ⟨c + 1, hc⟩⟩)) := by
  classical
  funext w
  apply Fin.ext
  dsimp only [rowPrefixProfile, capAdd, unitProfile]
  rw [ncard_split_le Fin.val (fun j => view p R ⟨r, j⟩ = w) c, ncard_fin_eq hc]
  grind

private theorem rectPrefixProfile_zero (p : Picture α) (R t : ℕ)
    (hr : 0 < p.rows) (c : Fin p.cols) :
    rectPrefixProfile p R t ⟨0, hr⟩ c = rowPrefixProfile p R t ⟨0, hr⟩ c := by
  funext w
  apply Fin.ext
  have hset : {x : p.Pos | x.row.val ≤ 0 ∧ x.col.val ≤ c.val ∧ view p R x = w} =
      {x : p.Pos | x.row.val = 0 ∧ x.col.val ≤ c.val ∧ view p R x = w} := by
    ext x; simp only [Set.mem_ofPred_eq]; grind
  simp only [rectPrefixProfile, rowPrefixProfile, hset]
  rw [ncard_pos_row_eq 0 hr]

private theorem rectPrefixProfile_succ (p : Picture α) (R t : ℕ)
    (r : ℕ) (hr : r + 1 < p.rows) (c : Fin p.cols) :
    rectPrefixProfile p R t ⟨r + 1, hr⟩ c =
      capAdd t (rectPrefixProfile p R t ⟨r, by omega⟩ c)
        (rowPrefixProfile p R t ⟨r + 1, hr⟩ c) := by
  funext w
  apply Fin.ext
  dsimp only [rectPrefixProfile, capAdd, rowPrefixProfile]
  rw [ncard_split_le (fun x : p.Pos => x.row.val) (fun x => x.col.val ≤ c.val ∧ view p R x = w) r,
    ncard_pos_row_eq (r + 1) hr]
  grind

private theorem rectPrefixProfile_last (p : Picture α) (R t : ℕ) (hp : p.IsNonempty) :
    rectPrefixProfile p R t ⟨p.rows - 1, Nat.sub_lt hp.1 Nat.zero_lt_one⟩
      ⟨p.cols - 1, Nat.sub_lt hp.2 Nat.zero_lt_one⟩ = profile p R t := by
  funext w
  apply Fin.ext
  dsimp only [rectPrefixProfile, profile]
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq]
  grind

/-- Single-cell consistency: the center of `cellView` matches `letter`. -/
private def CellOk (R t : ℕ) (a : Annot α R t) : Prop :=
  a.cellView ⟨R, by omega⟩ ⟨R, by omega⟩ = some a.letter

/-- Top-border consistency when the cell above is `#`: upper view entries are `none` and
`totSum = rowSum`. -/
private def TopOk (R t : ℕ) (a : Annot α R t) : Prop :=
  (∀ dr dc : Fin (2 * R + 1), dr.val < R → a.cellView dr dc = none) ∧ a.totSum = a.rowSum

/-- Bottom-border consistency when the cell below is `#`: lower view entries are `none`. -/
private def BotOk (R t : ℕ) (a : Annot α R t) : Prop :=
  ∀ dr dc : Fin (2 * R + 1), R < dr.val → a.cellView dr dc = none

/-- Left-border consistency when the cell to the left is `#`: left view entries are `none` and
`rowSum` starts at `unitProfile`. -/
private def LeftOk (R t : ℕ) (a : Annot α R t) : Prop :=
  (∀ dr dc : Fin (2 * R + 1), dc.val < R → a.cellView dr dc = none) ∧
    a.rowSum = unitProfile R t a.cellView

/-- Right-border consistency when the cell to the right is `#`: right view entries are `none`. -/
private def RightOk (R t : ℕ) (a : Annot α R t) : Prop :=
  ∀ dr dc : Fin (2 * R + 1), R < dc.val → a.cellView dr dc = none

/-- Vertical adjacency consistency between cell `a` above and cell `b` below. -/
private def VertOk (R t : ℕ) (a b : Annot α R t) : Prop :=
  (∀ (dr : Fin (2 * R)) (dc : Fin (2 * R + 1)),
    a.cellView ⟨dr.val + 1, by omega⟩ dc = b.cellView ⟨dr.val, by omega⟩ dc) ∧
  b.totSum = capAdd t a.totSum b.rowSum

/-- Horizontal adjacency consistency between cell `a` on the left and cell `b` on the right. -/
private def HorizOk (R t : ℕ) (a b : Annot α R t) : Prop :=
  (∀ (dr : Fin (2 * R + 1)) (dc : Fin (2 * R)),
    a.cellView dr ⟨dc.val + 1, by omega⟩ = b.cellView dr ⟨dc.val, by omega⟩) ∧
  b.rowSum = capAdd t a.rowSum (unitProfile R t b.cellView)

/-- Named local `2 × 2` window constraint checking view propagation, 2D prefix sums, and acceptance
of the total profile at the bottom-right corner against `Accept : Set (Profile α R t)`. -/
private structure FOWindowOk (R t : ℕ) (Accept : Set (Profile α R t))
    (τ : Tile (Annot α R t)) : Prop where
  ne_allBorder : τ ≠ Tile.allBorder
  cell_tl : ∀ a, τ.topLeft = some a → CellOk R t a
  cell_tr : ∀ a, τ.topRight = some a → CellOk R t a
  cell_bl : ∀ a, τ.bottomLeft = some a → CellOk R t a
  cell_br : ∀ a, τ.bottomRight = some a → CellOk R t a
  top_l : ∀ a, τ.topLeft = none → τ.bottomLeft = some a → TopOk R t a
  top_r : ∀ a, τ.topRight = none → τ.bottomRight = some a → TopOk R t a
  bot_l : ∀ a, τ.topLeft = some a → τ.bottomLeft = none → BotOk R t a
  bot_r : ∀ a, τ.topRight = some a → τ.bottomRight = none → BotOk R t a
  left_t : ∀ a, τ.topLeft = none → τ.topRight = some a → LeftOk R t a
  left_b : ∀ a, τ.bottomLeft = none → τ.bottomRight = some a → LeftOk R t a
  right_t : ∀ a, τ.topLeft = some a → τ.topRight = none → RightOk R t a
  right_b : ∀ a, τ.bottomLeft = some a → τ.bottomRight = none → RightOk R t a
  vert_l : ∀ a b, τ.topLeft = some a → τ.bottomLeft = some b → VertOk R t a b
  vert_r : ∀ a b, τ.topRight = some a → τ.bottomRight = some b → VertOk R t a b
  horiz_t : ∀ a b, τ.topLeft = some a → τ.topRight = some b → HorizOk R t a b
  horiz_b : ∀ a b, τ.bottomLeft = some a → τ.bottomRight = some b → HorizOk R t a b
  accept_br : ∀ a, τ = ⟨some a, none, none, none⟩ → a.totSum ∈ Accept

/-- The local `2 × 2` tile set for `FO ⊆ REC`. -/
private def foTiles (R t : ℕ) (Accept : Set (Profile α R t)) : Set (Tile (Annot α R t)) :=
  {τ | FOWindowOk R t Accept τ}

private theorem foTiles_topOk {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept))
    (r : Fin q.rows) (c : Fin q.cols) (hr : r.val = 0) : TopOk R t (q.entry r c) :=
  (hloc ⟨0, by omega⟩ ⟨c.val, by omega⟩).top_r _ (by grind) (by grind)

private theorem foTiles_botOk {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept))
    (r : Fin q.rows) (c : Fin q.cols) (hr : r.val + 1 = q.rows) : BotOk R t (q.entry r c) :=
  (hloc ⟨q.rows, by omega⟩ ⟨c.val, by omega⟩).bot_r _ (by grind) (by grind)

private theorem foTiles_leftOk {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept))
    (r : Fin q.rows) (c : Fin q.cols) (hc : c.val = 0) : LeftOk R t (q.entry r c) :=
  (hloc ⟨r.val, by omega⟩ ⟨0, by omega⟩).left_b _ (by grind) (by grind)

private theorem foTiles_rightOk {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept))
    (r : Fin q.rows) (c : Fin q.cols) (hc : c.val + 1 = q.cols) : RightOk R t (q.entry r c) :=
  (hloc ⟨r.val, by omega⟩ ⟨q.cols, by omega⟩).right_b _ (by grind) (by grind)

private theorem foTiles_vertOk {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept))
    {r₁ r₂ : Fin q.rows} (c : Fin q.cols) (hr : r₁.val + 1 = r₂.val) :
    VertOk R t (q.entry r₁ c) (q.entry r₂ c) :=
  (hloc ⟨r₂.val, by omega⟩ ⟨c.val, by omega⟩).vert_r _ _ (by grind) (by grind)

private theorem foTiles_horizOk {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept))
    (r : Fin q.rows) {c₁ c₂ : Fin q.cols} (hc : c₁.val + 1 = c₂.val) :
    HorizOk R t (q.entry r c₁) (q.entry r c₂) :=
  (hloc ⟨r.val, by omega⟩ ⟨c₂.val, by omega⟩).horiz_b _ _ (by grind) (by grind)

private theorem cellView_eq_of_step {R t : ℕ} {q : Picture (Annot α R t)}
    {r r' : Fin q.rows} {c c' : Fin q.cols} {dr₀ dr dc₀ dc dr' dc' : Fin (2 * R + 1)}
    (hdr : dr₀ = dr) (hdc : dc₀ = dc)
    (h1 : (q.entry r c).cellView dr₀ dc₀ = (q.entry r' c').cellView dr' dc')
    (h2 : (q.entry r' c').cellView dr' dc' = view (q.map Annot.letter) R ⟨r', c'⟩ dr' dc')
    (h3 : view (q.map Annot.letter) R ⟨r, c⟩ dr₀ dc₀ =
      view (q.map Annot.letter) R ⟨r', c'⟩ dr' dc') :
    (q.entry r c).cellView dr dc = view (q.map Annot.letter) R ⟨r, c⟩ dr dc := by
  subst hdr hdc
  exact (h1.trans h2).trans h3.symm

/-- Any picture local for `foTiles` has `cellView` agreeing everywhere with the true `view` of its
projected picture. -/
private theorem cellView_eq_view {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept)) :
    ∀ (k : ℕ) (r : Fin q.rows) (c : Fin q.cols) (dr dc : Fin (2 * R + 1)),
      Int.natAbs ((dr.val : ℤ) - R) + Int.natAbs ((dc.val : ℤ) - R) = k →
      (q.entry r c).cellView dr dc = view (q.map Annot.letter) R ⟨r, c⟩ dr dc := by
  intro k
  induction k with
  | zero =>
    intro r c dr dc hk
    have hR : R < 2 * R + 1 := by omega
    have hdr : dr = ⟨R, hR⟩ := Fin.ext (show dr.val = R by omega)
    have hdc : dc = ⟨R, hR⟩ := Fin.ext (show dc.val = R by omega)
    subst hdr hdc
    rw [(hloc ⟨r.val, by omega⟩ ⟨c.val, by omega⟩).cell_br _ (q.bordered_interior r c),
      view_center (p := q.map Annot.letter)]
    rfl
  | succ k ih =>
    intro r c dr dc hk
    rcases lt_trichotomy dr.val R with hltR | heqR | hgtR
    · rcases Nat.eq_zero_or_pos r.val with hr0 | hrp
      · exact (foTiles_topOk hloc r c hr0).1 dr dc hltR |>.trans
          (view_top_none (q.map Annot.letter) R ⟨r, c⟩ hr0 dr dc hltR).symm
      · let r' : Fin q.rows := ⟨r.val - 1, by omega⟩
        exact cellView_eq_of_step rfl rfl
          ((foTiles_vertOk hloc c (r₁ := r') (r₂ := r) (Nat.sub_add_cancel hrp)).1
            ⟨dr.val, by omega⟩ dc).symm
          (ih r' c ⟨dr.val + 1, by omega⟩ dc
            (show Int.natAbs (((dr.val + 1 : ℕ) : ℤ) - R) + _ = k by omega))
          (view_shift_row (q.map Annot.letter) R (x₁ := ⟨r', c⟩) (x₂ := ⟨r, c⟩)
            (Nat.sub_add_cancel hrp) rfl ⟨dr.val, by omega⟩ dc).symm
    · rcases lt_trichotomy dc.val R with hltC | heqC | hgtC
      · rcases Nat.eq_zero_or_pos c.val with hc0 | hcp
        · exact (foTiles_leftOk hloc r c hc0).1 dr dc hltC |>.trans
            (view_left_none (q.map Annot.letter) R ⟨r, c⟩ hc0 dr dc hltC).symm
        · let c' : Fin q.cols := ⟨c.val - 1, by omega⟩
          exact cellView_eq_of_step rfl rfl
            ((foTiles_horizOk hloc r (c₁ := c') (c₂ := c) (Nat.sub_add_cancel hcp)).1
              dr ⟨dc.val, by omega⟩).symm
            (ih r c' dr ⟨dc.val + 1, by omega⟩
              (show _ + Int.natAbs (((dc.val + 1 : ℕ) : ℤ) - R) = k by omega))
            (view_shift_col (q.map Annot.letter) R (x₁ := ⟨r, c'⟩) (x₂ := ⟨r, c⟩)
              rfl (Nat.sub_add_cancel hcp) dr ⟨dc.val, by omega⟩).symm
      · omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt c.isLt) with hlast | hlt
        · exact (foTiles_rightOk hloc r c hlast dr dc hgtC).trans
            (view_right_none (q.map Annot.letter) R ⟨r, c⟩ hlast dr dc hgtC).symm
        · exact cellView_eq_of_step rfl (Fin.ext (Nat.sub_add_cancel (by omega)))
            ((foTiles_horizOk hloc r (c₁ := c) (c₂ := ⟨c.val + 1, hlt⟩) rfl).1
              dr ⟨dc.val - 1, by omega⟩)
            (ih r ⟨c.val + 1, hlt⟩ dr ⟨dc.val - 1, by omega⟩
              (show _ + Int.natAbs (((dc.val - 1 : ℕ) : ℤ) - R) = k by omega))
            (view_shift_col (q.map Annot.letter) R (x₁ := ⟨r, c⟩)
              (x₂ := ⟨r, (⟨c.val + 1, hlt⟩ : Fin q.cols)⟩) rfl rfl dr ⟨dc.val - 1, by omega⟩)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt r.isLt) with hlast | hlt
      · exact (foTiles_botOk hloc r c hlast dr dc hgtR).trans
          (view_bottom_none (q.map Annot.letter) R ⟨r, c⟩ hlast dr dc hgtR).symm
      · exact cellView_eq_of_step (Fin.ext (Nat.sub_add_cancel (by omega))) rfl
          ((foTiles_vertOk hloc c (r₁ := r) (r₂ := ⟨r.val + 1, hlt⟩) rfl).1
            ⟨dr.val - 1, by omega⟩ dc)
          (ih ⟨r.val + 1, hlt⟩ c ⟨dr.val - 1, by omega⟩ dc
            (show Int.natAbs (((dr.val - 1 : ℕ) : ℤ) - R) + _ = k by omega))
          (view_shift_row (q.map Annot.letter) R (x₁ := ⟨r, c⟩)
            (x₂ := ⟨(⟨r.val + 1, hlt⟩ : Fin q.rows), c⟩) rfl rfl ⟨dr.val - 1, by omega⟩ dc)

/-- For a picture local for `foTiles`, `rowSum` equals the true left-to-right row prefix profile. -/
private theorem rowSum_eq_rowPrefixProfile {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept)) (r : Fin q.rows) :
    ∀ (c : ℕ) (hc : c < q.cols),
      (q.entry r ⟨c, hc⟩).rowSum = rowPrefixProfile (q.map Annot.letter) R t r ⟨c, hc⟩ := by
  have hview (r' : Fin q.rows) (c' : Fin q.cols) :
      (q.entry r' c').cellView = view (q.map Annot.letter) R ⟨r', c'⟩ :=
    funext fun dr => funext fun dc => cellView_eq_view hloc _ r' c' dr dc rfl
  intro c
  induction c with
  | zero =>
    intro hc
    rw [(foTiles_leftOk hloc r ⟨0, hc⟩ rfl).2, hview]
    exact (rowPrefixProfile_zero (q.map Annot.letter) R t r hc).symm
  | succ c ih =>
    intro hc
    rw [(foTiles_horizOk hloc r (c₁ := ⟨c, by omega⟩) (c₂ := ⟨c + 1, hc⟩) rfl).2, ih (by omega),
      hview]
    exact (rowPrefixProfile_succ (q.map Annot.letter) R t r c hc).symm

/-- For a picture local for `foTiles`, `totSum` equals the true 2D rectangular prefix profile. -/
private theorem totSum_eq_rectPrefixProfile {R t : ℕ} {Accept : Set (Profile α R t)}
    {q : Picture (Annot α R t)} (hloc : q.IsLocal (foTiles R t Accept)) (c : Fin q.cols) :
    ∀ (r : ℕ) (hr : r < q.rows),
      (q.entry ⟨r, hr⟩ c).totSum = rectPrefixProfile (q.map Annot.letter) R t ⟨r, hr⟩ c := by
  intro r
  induction r with
  | zero =>
    intro hr
    rw [(foTiles_topOk hloc ⟨0, hr⟩ c rfl).2, rowSum_eq_rowPrefixProfile hloc ⟨0, hr⟩ c.val c.isLt]
    exact (rectPrefixProfile_zero (q.map Annot.letter) R t hr c).symm
  | succ r ih =>
    intro hr
    rw [(foTiles_vertOk hloc c (r₁ := ⟨r, by omega⟩) (r₂ := ⟨r + 1, hr⟩) rfl).2, ih (by omega),
      rowSum_eq_rowPrefixProfile hloc ⟨r + 1, hr⟩ c.val c.isLt]
    exact (rectPrefixProfile_succ (q.map Annot.letter) R t r hr c).symm

/-- Canonical annotated lift of a picture `p` carrying true views and prefix profiles. -/
private noncomputable def canonicalAnnot (p : Picture α) (R t : ℕ) : Picture (Annot α R t) :=
  ⟨p.rows, p.cols, p.empty_iff, fun r c =>
    ⟨p.entry r c, view p R ⟨r, c⟩, rowPrefixProfile p R t r c, rectPrefixProfile p R t r c⟩⟩

@[local grind =]
private theorem canonicalAnnot_rows (p : Picture α) (R t : ℕ) :
    (canonicalAnnot p R t).rows = p.rows := rfl

@[local grind =]
private theorem canonicalAnnot_cols (p : Picture α) (R t : ℕ) :
    (canonicalAnnot p R t).cols = p.cols := rfl

@[local grind =]
private theorem canonicalAnnot_entry (p : Picture α) (R t : ℕ)
    (r : Fin (canonicalAnnot p R t).rows) (c : Fin (canonicalAnnot p R t).cols) :
    (canonicalAnnot p R t).entry r c =
      ⟨p.entry ⟨r.val, r.isLt⟩ ⟨c.val, c.isLt⟩,
       view p R ⟨⟨r.val, r.isLt⟩, ⟨c.val, c.isLt⟩⟩,
       rowPrefixProfile p R t ⟨r.val, r.isLt⟩ ⟨c.val, c.isLt⟩,
       rectPrefixProfile p R t ⟨r.val, r.isLt⟩ ⟨c.val, c.isLt⟩⟩ := rfl

@[local grind =]
private theorem canonicalAnnot_cellView (p : Picture α) (R t : ℕ)
    (r : Fin (canonicalAnnot p R t).rows) (c : Fin (canonicalAnnot p R t).cols)
    (dr dc : Fin (2 * R + 1)) :
    ((canonicalAnnot p R t).entry r c).cellView dr dc =
      view p R ⟨⟨r.val, r.isLt⟩, ⟨c.val, c.isLt⟩⟩ dr dc := rfl

attribute [local grind =] view_of_mem
local grind_pattern view_eq_none_iff => view p R x dr dc

/-- Every nonempty picture `p` whose profile lies in `Accept` has a canonical local lift under
`foTiles R t Accept`. -/
private theorem isLocal_canonicalAnnot {R t : ℕ} {Accept : Set (Profile α R t)}
    {p : Picture α} (hp : p.IsNonempty) (hacc : profile p R t ∈ Accept) :
    (canonicalAnnot p R t).IsLocal (foTiles R t Accept) := by
  intro r c
  have hcell r' c' a (ha : (canonicalAnnot p R t).bordered r' c' = some a) : CellOk R t a := by
    unfold CellOk; grind
  have htop c' a (h1 : (canonicalAnnot p R t).bordered ⟨r.val, by omega⟩ c' = none)
      (h2 : (canonicalAnnot p R t).bordered ⟨r.val + 1, by omega⟩ c' = some a) : TopOk R t a := by
    have h0 := rectPrefixProfile_zero p R t (by grind) ⟨c'.val - 1, by grind⟩
    exact ⟨fun dr dc hdr => by grind, by grind⟩
  have hbot c' a (h1 : (canonicalAnnot p R t).bordered ⟨r.val, by omega⟩ c' = some a)
      (h2 : (canonicalAnnot p R t).bordered ⟨r.val + 1, by omega⟩ c' = none) : BotOk R t a :=
    fun dr dc hdr => by grind
  have hleft r' a (h1 : (canonicalAnnot p R t).bordered r' ⟨c.val, by omega⟩ = none)
      (h2 : (canonicalAnnot p R t).bordered r' ⟨c.val + 1, by omega⟩ = some a) : LeftOk R t a := by
    have h0 := rowPrefixProfile_zero p R t ⟨r'.val - 1, by grind⟩ (by grind)
    exact ⟨fun dr dc hdc => by grind, by grind⟩
  have hright r' a (h1 : (canonicalAnnot p R t).bordered r' ⟨c.val, by omega⟩ = some a)
      (h2 : (canonicalAnnot p R t).bordered r' ⟨c.val + 1, by omega⟩ = none) : RightOk R t a :=
    fun dr dc hdc => by grind
  have hvert c' a b (h1 : (canonicalAnnot p R t).bordered ⟨r.val, by omega⟩ c' = some a)
      (h2 : (canonicalAnnot p R t).bordered ⟨r.val + 1, by omega⟩ c' = some b) :
      VertOk R t a b := by
    have hs := rectPrefixProfile_succ p R t (r.val - 1) (by grind) ⟨c'.val - 1, by grind⟩
    refine ⟨fun dr dc => ?_, by grind⟩
    have hv := view_shift_row p R
      (x₁ := ⟨⟨r.val - 1, by grind⟩, ⟨c'.val - 1, by grind⟩⟩)
      (x₂ := ⟨⟨r.val, by grind⟩, ⟨c'.val - 1, by grind⟩⟩) (by grind) rfl dr dc
    grind
  have hhoriz r' a b (h1 : (canonicalAnnot p R t).bordered r' ⟨c.val, by omega⟩ = some a)
      (h2 : (canonicalAnnot p R t).bordered r' ⟨c.val + 1, by omega⟩ = some b) :
      HorizOk R t a b := by
    have hs := rowPrefixProfile_succ p R t ⟨r'.val - 1, by grind⟩ (c.val - 1) (by grind)
    refine ⟨fun dr dc => ?_, by grind⟩
    have hv := view_shift_col p R
      (x₁ := ⟨⟨r'.val - 1, by grind⟩, ⟨c.val - 1, by grind⟩⟩)
      (x₂ := ⟨⟨r'.val - 1, by grind⟩, ⟨c.val, by grind⟩⟩) rfl (by grind) dr dc
    grind
  have hbr a (hwin : (canonicalAnnot p R t).window r c = ⟨some a, none, none, none⟩) :
      a.totSum ∈ Accept := by
    have h1 : ((canonicalAnnot p R t).window r c).topLeft = some a := congrArg Tile.topLeft hwin
    have h2 : ((canonicalAnnot p R t).window r c).topRight = none := congrArg Tile.topRight hwin
    have h3 : ((canonicalAnnot p R t).window r c).bottomLeft = none := congrArg Tile.bottomLeft hwin
    have hlast := rectPrefixProfile_last p R t hp
    have : a.totSum = profile p R t := by grind
    rwa [this]
  refine ⟨window_ne_allBorder_of_isNonempty (p := canonicalAnnot p R t) hp r c, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbr⟩ <;>
    dsimp only [window]
  all_goals first | exact hcell _ _ | exact htop _ | exact hbot _ | exact hleft _ | exact hright _ |
    exact hvert _ | exact hhoriz _

/-- Every first-order definable picture language over a finite alphabet is recognizable by a tiling
system (`FO ⊆ REC`). -/
theorem FODefinable.isRecognizable [Finite α] {L : Set (Picture α)} (hL : FODefinable L) :
    IsRecognizable L := by
  obtain ⟨ψ, hψ⟩ := hL
  set n := FO.quantifierRank ψ
  set R := (3 ^ n - 1) / 2
  set t := n * (2 * R + 1) ^ 2 + 1
  let Accept : Set (Profile α R t) :=
    {μ | ∃ p' : Picture α, p'.IsNonempty ∧ profile p' R t = μ ∧ p'.Pos ⊨ ψ}
  refine IsRecognizable.of_tilingOnNonempty (foTiles R t Accept) Annot.letter fun p hp => ?_
  rw [hψ p]
  constructor
  · rintro ⟨q, hloc, rfl⟩
    have hqne : q.IsNonempty := hp
    let rLast : Fin q.rows := ⟨q.rows - 1, Nat.sub_lt hqne.1 Nat.zero_lt_one⟩
    let cLast : Fin q.cols := ⟨q.cols - 1, Nat.sub_lt hqne.2 Nat.zero_lt_one⟩
    have hmem : (q.entry rLast cLast).totSum ∈ Accept :=
      (hloc ⟨q.rows, by omega⟩ ⟨q.cols, by omega⟩).accept_br _ (by ext1 <;> grind)
    have htot : (q.entry rLast cLast).totSum = profile (q.map Annot.letter) R t :=
      (totSum_eq_rectPrefixProfile hloc cLast rLast.val rLast.isLt).trans
        (rectPrefixProfile_last (q.map Annot.letter) R t hqne)
    obtain ⟨p', _, hprof, hsat⟩ := htot ▸ hmem
    exact (realize_sentence_iff_of_profile_eq ψ hqne hprof.symm).2 hsat
  · intro hsat
    exact ⟨canonicalAnnot p R t, isLocal_canonicalAnnot hp ⟨p, hp, rfl, hsat⟩,
      Picture.ext rfl rfl fun _ _ => rfl⟩

end FOToRec

/-! ### Main Theorem: `REC = EMSO` ([GiammarresiRestivo1997, §8.2, Theorem 8.2]) -/

/-- **Existential MSO-definable picture languages over a finite alphabet are tiling-recognizable**
(`EMSO ⊆ REC`, second direction of [GiammarresiRestivo1997, Theorem 8.2]). -/
theorem EMSODefinable.isRecognizable {α : Type u} [Finite α] {L : Set (Picture α)}
    (hL : EMSODefinable L) : IsRecognizable L := by
  obtain ⟨Φ, hmon, hΦ⟩ := hL
  obtain ⟨ψ, hψ⟩ := exists_foSentence_map_fst Φ hmon
  have hfo : FODefinable {q : Picture (α × (Φ.Var → Bool)) | q.Pos ⊨ ψ} :=
    ⟨ψ, fun _ => Iff.rfl⟩
  have hrec := hfo.isRecognizable.map Prod.fst
  have hEq : Picture.map Prod.fst '' {q : Picture (α × (Φ.Var → Bool)) | q.Pos ⊨ ψ} = L := by
    ext p
    rw [hΦ p, hψ p]
    rfl
  rwa [hEq] at hrec

/-- **Giammarresi–Restivo–Seibert–Thomas theorem (`REC = EMSO`)**
([GiammarresiRestivo1997, §8.2, Theorem 8.2], [GiammarresiRestivoSeibertThomas1996]):
over a finite alphabet `α`, a picture language is recognizable by a finite tiling system if and
only if it is definable by a monadic existential second-order sentence over the picture signature
`{S₁, S₂, (P_a)_{a ∈ α}}`. -/
theorem isRecognizable_iff_emsoDefinable {α : Type u} [Finite α] {L : Set (Picture α)} :
    IsRecognizable L ↔ EMSODefinable L :=
  ⟨IsRecognizable.emsoDefinable, EMSODefinable.isRecognizable⟩

/-! ### Concrete picture languages exercising both translations -/

section ConcreteExample

/-- Nonempty Boolean chessboard pictures with top-left entry `true`. -/
private def chessLang : Set (Picture Bool) :=
  {p | p.IsNonempty ∧ ∀ r c, p.entry r c = decide ((r.val + c.val) % 2 = 0)}

/-- A `1 × 1` Boolean picture containing `true`. -/
private def singleTrue : Picture Bool := ⟨1, 1, by decide, fun _ _ => true⟩

/-- The `2 × 2` Boolean checkerboard picture `[[true, false], [false, true]]`. -/
private def checker2x2 : Picture Bool :=
  ⟨2, 2, by decide, fun r c => decide ((r.val + c.val) % 2 = 0)⟩

/-- The `2 × 2` all-`true` Boolean picture. -/
private def allTrue2x2 : Picture Bool := ⟨2, 2, by decide, fun _ _ => true⟩

private theorem chess_entry_eq {p : Picture Bool} (hp : p.IsNonempty)
    (h00 : p.entry ⟨0, hp.1⟩ ⟨0, hp.2⟩ = true)
    (hrow : ∀ (r : ℕ) (hr : r + 1 < p.rows) (c : Fin p.cols),
      p.entry ⟨r, by omega⟩ c ≠ p.entry ⟨r + 1, hr⟩ c)
    (hcol : ∀ (r : Fin p.rows) (c : ℕ) (hc : c + 1 < p.cols),
      p.entry r ⟨c, by omega⟩ ≠ p.entry r ⟨c + 1, hc⟩)
    (r : Fin p.rows) (c : Fin p.cols) :
    p.entry r c = decide ((r.val + c.val) % 2 = 0) := by
  have hfirst : ∀ (i : ℕ) (hi : i < p.rows),
      p.entry ⟨i, hi⟩ ⟨0, hp.2⟩ = decide (i % 2 = 0) := by
    intro i; induction i with
    | zero => intro _; simpa using h00
    | succ i ih =>
      intro hi
      have hne := hrow i hi ⟨0, hp.2⟩
      rw [ih (by omega)] at hne
      cases he : p.entry ⟨i + 1, hi⟩ ⟨0, hp.2⟩ <;> simp [he] at hne ⊢ <;> omega
  suffices ∀ (j : ℕ) (hj : j < p.cols),
      p.entry r ⟨j, hj⟩ = decide ((r.val + j) % 2 = 0) from this c.val c.isLt
  intro j; induction j with
  | zero => intro _; simpa using hfirst r.val r.isLt
  | succ j ih =>
    intro hj
    have hne := hcol r j hj
    rw [ih (by omega)] at hne
    cases he : p.entry r ⟨j + 1, hj⟩ <;> simp [he] at hne ⊢ <;> omega

/-- Tiling system recognizing `chessLang`. -/
private def chessTiling : TilingSystem Bool Bool where
  tiles := {τ | τ ≠ Tile.allBorder ∧
    (τ.topLeft = none → τ.topRight = none → τ.bottomLeft = none → τ.bottomRight = some true) ∧
    (∀ a b, τ.bottomLeft = some a → τ.bottomRight = some b → a ≠ b) ∧
    (∀ a b, τ.topRight = some a → τ.bottomRight = some b → a ≠ b)}
  proj := id

private theorem chessTiling_language : chessTiling.language = chessLang := by
  ext p
  simp only [TilingSystem.mem_language, chessLang, Set.mem_ofPred_eq, chessTiling, map_id,
    exists_eq_right]
  constructor
  · intro hloc
    have hne : p.IsNonempty := by_contra fun hnot => by
      obtain rfl := not_isNonempty_iff_eq_empty.1 hnot
      exact (isLocal_empty_iff.1 hloc).1 rfl
    refine ⟨hne, chess_entry_eq hne ?_
      (fun r hr c => (hloc ⟨r + 1, by omega⟩ ⟨c.val, by omega⟩).2.2.2 _ _ (by grind) (by grind))
      (fun r c hc => (hloc ⟨r.val, by omega⟩ ⟨c + 1, by omega⟩).2.2.1 _ _ (by grind) (by grind))⟩
    have h0 := (hloc ⟨0, by omega⟩ ⟨0, by omega⟩).2.1 (by grind) (by grind) (by grind)
    grind
  · rintro ⟨hp, hentry⟩ r c
    refine ⟨window_ne_allBorder_of_isNonempty hp r c,
      fun htl htr hbl => by grind,
      fun a b ha hb h => by grind,
      fun a b ha hb h => by grind⟩

/-- Exercise `REC → EMSO` on `chessLang`: accepts `singleTrue` and `checker2x2`, rejects
`Picture.empty Bool` and `allTrue2x2`. -/
private example :
    chessTiling.toESO.IsMonadic ∧
    ¬ chessTiling.toESO.Realize (Picture.empty Bool).Pos ∧
    chessTiling.toESO.Realize singleTrue.Pos ∧
    chessTiling.toESO.Realize checker2x2.Pos ∧
    ¬ chessTiling.toESO.Realize allTrue2x2.Pos := by
  simp only [chessTiling.isMonadic_toESO, chessTiling.realize_toESO, chessTiling_language,
    chessLang, Set.mem_ofPred_eq, true_and]
  refine ⟨fun h => not_isNonempty_empty h.1,
    ⟨⟨by decide, by decide⟩, fun r c => by
      have hr : r.val < 1 := r.isLt; have hc : c.val < 1 := c.isLt; simp [singleTrue]; omega⟩,
    ⟨⟨by decide, by decide⟩, fun _ _ => rfl⟩, fun h => ?_⟩
  have := h.2 ⟨0, by decide⟩ ⟨1, by decide⟩
  simp [allTrue2x2] at this

private abbrev bLabel (b : Bool) : (Picture.language Bool).Relations 1 := Rel.label b
private abbrev bSuccRow : (Picture.language Bool).Relations 2 := Rel.succRow
private abbrev bSuccCol : (Picture.language Bool).Relations 2 := Rel.succCol

/-- Direct FO sentence defining `chessLang`. -/
private noncomputable def chessFOSentence : (Picture.language Bool).Sentence :=
  FO.closeEx (Fin 1) (FO.varEq 0 0) ⊓
    FO.closeAll (Fin 1) ((FO.isZero bSuccRow 0 ⊓ FO.isZero bSuccCol 0) ⟹
      FO.rel₁ (bLabel true) 0) ⊓
    FO.closeAll (Fin 2) ((FO.rel₂ bSuccRow 0 1 ⊔ FO.rel₂ bSuccCol 0 1) ⟹
      ∼(FO.rel₁ (bLabel true) 0 ⇔ FO.rel₁ (bLabel true) 1))

private theorem realize_chessFOSentence (p : Picture Bool) :
    p.Pos ⊨ chessFOSentence ↔ p ∈ chessLang := by
  simp only [chessFOSentence, Sentence.realize_inf, FO.realize_closeEx, FO.realize_closeAll,
    FO.realize_varEq, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_iff, FO.realize_rel₁, FO.realize_rel₂,
    FO.isZero, chessLang, Set.mem_ofPred_eq]
  change ((((∃ v : Fin 1 → p.Pos, True) ∧
      ∀ v : Fin 1 → p.Pos,
        ((∀ z : p.Pos, ¬ (z.row.val + 1 = (v 0).row.val ∧ z.col = (v 0).col)) ∧
         (∀ z : p.Pos, ¬ (z.row = (v 0).row ∧ z.col.val + 1 = (v 0).col.val))) →
        p.entry (v 0).row (v 0).col = true) ∧
      ∀ v : Fin 2 → p.Pos,
        (((v 0).row.val + 1 = (v 1).row.val ∧ (v 0).col = (v 1).col) ∨
         ((v 0).row = (v 1).row ∧ (v 0).col.val + 1 = (v 1).col.val)) →
        ¬ (p.entry (v 0).row (v 0).col = true ↔ p.entry (v 1).row (v 1).col = true))) ↔
    p.IsNonempty ∧ ∀ r c, p.entry r c = decide ((r.val + c.val) % 2 = 0)
  constructor
  · rintro ⟨⟨⟨v, _⟩, h0⟩, hadj⟩
    have hp : p.IsNonempty := (nonempty_pos_iff p).1 ⟨v 0⟩
    refine ⟨hp, chess_entry_eq hp ?_ ?_ ?_⟩
    · exact h0 (fun _ => ⟨⟨0, hp.1⟩, ⟨0, hp.2⟩⟩)
        ⟨fun z hz => by dsimp only at hz; omega, fun z hz => by dsimp only at hz; omega⟩
    · intro r hr c hEq
      exact hadj ![⟨⟨r, by omega⟩, c⟩, ⟨⟨r + 1, hr⟩, c⟩] (Or.inl ⟨rfl, rfl⟩)
        ⟨fun h => hEq.symm.trans h, fun h => hEq.trans h⟩
    · intro r c hc hEq
      exact hadj ![⟨r, ⟨c, by omega⟩⟩, ⟨r, ⟨c + 1, hc⟩⟩] (Or.inr ⟨rfl, rfl⟩)
        ⟨fun h => hEq.symm.trans h, fun h => hEq.trans h⟩
  · rintro ⟨hp, hentry⟩
    refine ⟨⟨⟨fun _ => ⟨⟨0, hp.1⟩, ⟨0, hp.2⟩⟩, trivial⟩, fun v ⟨hR, hC⟩ => ?_⟩, fun v hv hiff => ?_⟩
    · have hr0 : (v 0).row.val = 0 := by_contra fun hne =>
        hR ⟨⟨(v 0).row.val - 1, by grind⟩, (v 0).col⟩ ⟨by grind, rfl⟩
      have hc0 : (v 0).col.val = 0 := by_contra fun hne =>
        hC ⟨(v 0).row, ⟨(v 0).col.val - 1, by grind⟩⟩ ⟨rfl, by grind⟩
      simp [hentry, hr0, hc0]
    · grind

/-- Exercise `EMSO → REC` on `chessLang` and verify `{Picture.empty Bool}` is local, recognizable,
and EMSO-definable. -/
private example :
    (∃ (Γ : Type) (T : TilingSystem Bool Γ),
      Picture.empty Bool ∉ T.language ∧ singleTrue ∈ T.language ∧
      checker2x2 ∈ T.language ∧ allTrue2x2 ∉ T.language) ∧
    (IsLocalLanguage ({Picture.empty Bool} : Set (Picture Bool)) ∧
      IsRecognizable ({Picture.empty Bool} : Set (Picture Bool)) ∧
      EMSODefinable ({Picture.empty Bool} : Set (Picture Bool))) := by
  have hemso : EMSODefinable chessLang :=
    FODefinable.emsoDefinable ⟨chessFOSentence, fun p => (realize_chessFOSentence p).symm⟩
  obtain ⟨Γ, T, hT⟩ := hemso.isRecognizable
  have hlocE : IsLocalLanguage ({Picture.empty Bool} : Set (Picture Bool)) :=
    ⟨{Tile.allBorder}, localLanguage_singleton_allBorder⟩
  have hrecE : IsRecognizable ({Picture.empty Bool} : Set (Picture Bool)) :=
    IsRecognizable.of_local hlocE
  refine ⟨⟨Γ, T, ?_, ?_, ?_, ?_⟩, hlocE, hrecE, hrecE.emsoDefinable⟩
  · rw [hT]; exact fun h => not_isNonempty_empty h.1
  · rw [hT]
    exact ⟨⟨by decide, by decide⟩, fun r c => by
      have hr : r.val < 1 := r.isLt; have hc : c.val < 1 := c.isLt; simp [singleTrue]; omega⟩
  · rw [hT]; exact ⟨⟨by decide, by decide⟩, fun _ _ => rfl⟩
  · rw [hT]; intro h; have := h.2 ⟨0, by decide⟩ ⟨1, by decide⟩; simp [allTrue2x2] at this

end ConcreteExample

end Cslib.Picture

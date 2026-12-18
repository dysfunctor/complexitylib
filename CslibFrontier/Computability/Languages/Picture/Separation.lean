/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Picture.Closure
public import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Strict Hierarchy and Non-Closure Theorems for Picture Languages

This module proves the foundational separation and non-closure theorems of two-dimensional
language theory [Giammarresi and Restivo][GiammarresiRestivo1997]:

* **Strict inclusion `LOC ⊊ REC`**: the language `evenCols α` of nonempty pictures with an even
  number of columns is recognizable over any finite alphabet (`isRecognizable_evenCols`) but is
  not local over any nonempty alphabet (`not_isLocalLanguage_evenCols`), since every `2 × 2`
  window of a `1 × 3` constant picture already occurs in the `1 × 4` constant picture; projecting
  `evenCols Unit` onto any symbol yields `LOC ⊊ REC` over any nonempty alphabet without requiring
  finiteness (`exists_isRecognizable_not_isLocalLanguage`).
* **Non-closure of `LOC` under union**: over any alphabet with at least two distinct symbols,
  the union of two local languages (`a b*` and `b* a` of height `1`) is not local
  (`exists_isLocalLanguage_not_isLocalLanguage_union`).
* **Non-closure of `REC` under complementation**: over any alphabet with at least two
  symbols, the language `doubleSquare α` of `n × 2n` pictures `Q ⊘ Q` consisting of two identical
  nonempty `n × n` squares is not recognizable (`not_isRecognizable_doubleSquare`, via a
  pigeonhole counting argument across the middle column seam), whereas over any finite alphabet
  both its complement in `α⁺⁺` (`isRecognizable_complInNonempty_doubleSquare`) and its full
  complement in `α**` (`isRecognizable_compl_doubleSquare`) are recognizable; together with `∅` on
  infinite alphabets, this yields non-closure of `REC` under complementation over any nontrivial
  alphabet (`exists_isRecognizable_not_isRecognizable_complInNonempty`,
  `exists_isRecognizable_not_isRecognizable_compl`).

## Main definitions

* `Cslib.Picture.evenCols`: nonempty pictures with an even number of columns.
* `Cslib.Picture.squares`: nonempty square pictures (`rows = cols`).
* `Cslib.Picture.doubleSquare`: `n × 2n` pictures of the form `Q ⊘ Q` for a nonempty `n × n`
  square `Q`.

## Main results

* `Cslib.Picture.isRecognizable_evenCols`, `Cslib.Picture.not_isLocalLanguage_evenCols`,
  `Cslib.Picture.exists_isRecognizable_not_isLocalLanguage`: strict inclusion `LOC ⊊ REC`.
* `Cslib.Picture.exists_isLocalLanguage_not_isLocalLanguage_union`: `LOC` is not closed under
  union.
* `Cslib.Picture.isRecognizable_squares`: the language of nonempty squares belongs to `REC`.
* `Cslib.Picture.not_isRecognizable_doubleSquare`: `doubleSquare α` is not in `REC` over any
  nontrivial alphabet.
* `Cslib.Picture.isRecognizable_complInNonempty_doubleSquare`,
  `Cslib.Picture.isRecognizable_compl_doubleSquare`: the complement of `doubleSquare α` (both in
  `α⁺⁺` and in `α**`) belongs to `REC` over any finite alphabet.
* `Cslib.Picture.exists_isRecognizable_not_isRecognizable_complInNonempty`,
  `Cslib.Picture.exists_isRecognizable_not_isRecognizable_compl`: `REC` is not closed under
  complementation.

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997]
-/

public section

universe u v

namespace Cslib.Picture

variable {α : Type u}

/-! ### Strict inclusion `LOC ⊊ REC` via even-width pictures -/

/-- The language of nonempty pictures with an even number of columns. -/
@[expose] def evenCols (α : Type u) : Set (Picture α) :=
  {p | p.IsNonempty ∧ Even p.cols}

/-- Over any finite alphabet, `evenCols α` is recognizable (`REC`). -/
theorem isRecognizable_evenCols (α : Type u) [Finite α] : IsRecognizable (evenCols α) := by
  let Γ := α × Bool
  let valid (t : Tile Γ) : Prop :=
    (t.topLeft = none → ∀ x, t.topRight = some x → x.2 = false) ∧
    (t.bottomLeft = none → ∀ x, t.bottomRight = some x → x.2 = false) ∧
    (t.topRight = none → ∀ x, t.topLeft = some x → x.2 = true) ∧
    (t.bottomRight = none → ∀ x, t.bottomLeft = some x → x.2 = true) ∧
    (∀ x y, t.topLeft = some x → t.topRight = some y → y.2 = !x.2) ∧
    (∀ x y, t.bottomLeft = some x → t.bottomRight = some y → y.2 = !x.2)
  refine IsRecognizable.of_tilingOnNonempty {t | valid t} Prod.fst fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    refine ⟨⟨hqr, hqc⟩, ?_⟩
    have h0 : (q.entry ⟨0, hqr⟩ ⟨0, hqc⟩).2 = false :=
      (hqw ⟨0, by omega⟩ ⟨0, by omega⟩).2.1 (by grind) _ (by grind)
    have hstep (c : ℕ) (hc : c + 1 < q.cols) :
        (q.entry ⟨0, hqr⟩ ⟨c + 1, hc⟩).2 = !(q.entry ⟨0, hqr⟩ ⟨c, by omega⟩).2 :=
      (hqw ⟨0, by omega⟩ ⟨c + 1, by omega⟩).2.2.2.2.2 _ _ (by grind) (by grind)
    have hparity : ∀ c (hc : c < q.cols),
        (q.entry ⟨0, hqr⟩ ⟨c, hc⟩).2 = decide (c % 2 = 1) := by
      intro c
      induction c with
      | zero => intro _; simpa using h0
      | succ c ih =>
        intro hc
        rw [hstep c hc, ih (by omega)]
        grind
    have hlast : (q.entry ⟨0, hqr⟩ ⟨q.cols - 1, by omega⟩).2 = true :=
      (hqw ⟨0, by omega⟩ ⟨q.cols, by omega⟩).2.2.2.1 (by grind) _ (by grind)
    have hmod : (q.cols - 1) % 2 = 1 := by
      simpa using (hparity (q.cols - 1) (by omega)).symm.trans hlast
    exact ⟨q.cols / 2, by grind⟩
  · rintro ⟨⟨hpr, hpc⟩, ⟨k, hk⟩⟩
    let q : Picture Γ :=
      ⟨p.rows, p.cols, p.empty_iff, fun r c => (p.entry r c, decide (c.val % 2 = 1))⟩
    have hqr : q.rows = p.rows := rfl
    have hqc : q.cols = p.cols := rfl
    have hqe (r : Fin q.rows) (c : Fin q.cols) : (q.entry r c).2 = decide (c.val % 2 = 1) := rfl
    have hpair (i : Fin (p.rows + 2)) (j : Fin (p.cols + 1)) :
        (q.bordered i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = none →
          ∀ x, q.bordered i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = some x → x.2 = false) ∧
        (q.bordered i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = none →
          ∀ x, q.bordered i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = some x → x.2 = true) ∧
        (∀ x y, q.bordered i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = some x →
          q.bordered i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = some y → y.2 = !x.2) :=
      ⟨by grind, by grind, fun x y h1 h2 => by
        rcases Nat.mod_two_eq_zero_or_one (j.val - 1) with hmod | hmod <;> grind⟩
    refine ⟨q, fun r c => ?_, rfl⟩
    have ht := hpair ⟨r.val, by omega⟩ c
    have hb := hpair ⟨r.val + 1, by omega⟩ c
    exact ⟨ht.1, hb.1, ht.2.1, hb.2.1, ht.2.2, hb.2.2⟩

private theorem not_isLocalLanguage_of_const_even {a : α} {L : Set (Picture α)}
    (h4 : Picture.const 1 4 (by decide) a ∈ L) (h3 : Picture.const 1 3 (by decide) a ∉ L) :
    ¬ IsLocalLanguage L := by
  rintro ⟨Θ, rfl⟩
  refine h3 fun r c => ?_
  let c' : Fin ((Picture.const 1 4 (by decide) a).cols + 1) :=
    if c.val ≤ 2 then ⟨c.val, by grind⟩ else ⟨4, by grind⟩
  suffices (Picture.const 1 3 (by decide) a).window r c =
      (Picture.const 1 4 (by decide) a).window r c' from this ▸ h4 r c'
  ext1 <;> simp only [window] <;> grind

/-- Over any nonempty alphabet, `evenCols α` is not a local picture language (`∉ LOC`). -/
theorem not_isLocalLanguage_evenCols (α : Type u) [Nonempty α] :
    ¬ IsLocalLanguage (evenCols α) :=
  not_isLocalLanguage_of_const_even (a := Classical.arbitrary α)
    ⟨⟨Nat.zero_lt_one, Nat.zero_lt_succ 3⟩, ⟨2, rfl⟩⟩
    fun ⟨_, ⟨k, hk⟩⟩ => by
      simp only [const_cols] at hk
      omega

/-- Strict inclusion `LOC ⊊ REC` over any nonempty alphabet [GiammarresiRestivo1997]. -/
theorem exists_isRecognizable_not_isLocalLanguage (α : Type u) [Nonempty α] :
    ∃ L : Set (Picture α), IsRecognizable L ∧ ¬ IsLocalLanguage L := by
  let a : α := Classical.arbitrary α
  refine ⟨Picture.map (fun _ : Unit => a) '' evenCols Unit,
    (isRecognizable_evenCols Unit).map _,
    not_isLocalLanguage_of_const_even (a := a)
      ⟨Picture.const 1 4 (by decide) (), ⟨⟨Nat.zero_lt_one, Nat.zero_lt_succ 3⟩, ⟨2, rfl⟩⟩, rfl⟩
      ?_⟩
  rintro ⟨q, ⟨_, ⟨k, hk⟩⟩, hq⟩
  have h3 : q.cols = 3 := congrArg Picture.cols hq
  omega

/-! ### Non-closure of `LOC` under union -/

/-- The class `LOC` of local picture languages is not closed under union over any alphabet with
at least two distinct symbols [GiammarresiRestivo1997]. -/
theorem exists_isLocalLanguage_not_isLocalLanguage_union (α : Type u) [Nontrivial α] :
    ∃ L₁ L₂ : Set (Picture α), IsLocalLanguage L₁ ∧ IsLocalLanguage L₂ ∧
      ¬ IsLocalLanguage (L₁ ∪ L₂) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let L₁ : Set (Picture α) :=
    {p | ∃ hr : p.rows = 1, ∃ hc : 0 < p.cols,
      p.entry ⟨0, by omega⟩ ⟨0, hc⟩ = a ∧
      ∀ c : Fin p.cols, 0 < c.val → p.entry ⟨0, by omega⟩ c = b}
  let L₂ : Set (Picture α) := Picture.reverseCols '' L₁
  let Θ₁ : Set (Tile α) :=
    {t | ¬ (t.topRight.isSome ∧ t.bottomRight.isSome) ∧
      (t.bottomLeft = none → ∀ x, t.bottomRight = some x → x = a) ∧
      (t.bottomLeft.isSome → ∀ x, t.bottomRight = some x → x = b)}
  have hL₁_local : IsLocalLanguage L₁ := by
    refine IsLocalLanguage.of_eq_on_isNonempty ⟨Θ₁, rfl⟩ fun p hp => ?_
    constructor
    · intro hpw
      have hrows1 : p.rows = 1 := (rows_eq_one_iff_not_vert_isSome hp).2 fun r c => (hpw r c).1
      have h0 : p.entry ⟨0, by omega⟩ ⟨0, hp.2⟩ = a :=
        (hpw ⟨0, by omega⟩ ⟨0, by omega⟩).2.1 (by grind) _ (by grind)
      have htail (c : Fin p.cols) (hc : 0 < c.val) : p.entry ⟨0, by omega⟩ c = b :=
        (hpw ⟨0, by omega⟩ ⟨c.val, by omega⟩).2.2
          (Option.isSome_iff_exists.2 ⟨p.entry ⟨0, hp.1⟩ ⟨c.val - 1, by omega⟩, by grind⟩) _
          (by grind)
      exact ⟨hrows1, hp.2, h0, htail⟩
    · rintro ⟨hr, hc, h0, htail⟩ r c
      refine ⟨(rows_eq_one_iff_not_vert_isSome ⟨by omega, hc⟩).1 hr r c, by grind, ?_⟩
      intro h1 x h2
      obtain ⟨_, hy⟩ := Option.isSome_iff_exists.1 h1
      have := htail ⟨c.val, by grind⟩ (by grind)
      grind
  have hL₂_local : IsLocalLanguage L₂ := hL₁_local.reverseCols
  refine ⟨L₁, L₂, hL₁_local, hL₂_local, ?_⟩
  rintro ⟨Θ, hEq⟩
  let p₁ : Picture α := ⟨1, 3, by decide, fun _ c => if c.val = 0 then a else b⟩
  let p₂ : Picture α := p₁.reverseCols
  let p₃ : Picture α := ⟨1, 4, by decide, fun _ c => if c.val = 0 ∨ c.val = 3 then a else b⟩
  have hp₁r : p₁.rows = 1 := rfl
  have hp₁c : p₁.cols = 3 := rfl
  have hp₁e (r : Fin p₁.rows) (c : Fin p₁.cols) : p₁.entry r c = if c.val = 0 then a else b := rfl
  have hp₃r : p₃.rows = 1 := rfl
  have hp₃c : p₃.cols = 4 := rfl
  have hp₃e (r : Fin p₃.rows) (c : Fin p₃.cols) :
      p₃.entry r c = if c.val = 0 ∨ c.val = 3 then a else b := rfl
  have hp₁_mem : p₁ ∈ L₁ :=
    ⟨rfl, Nat.zero_lt_succ 2, rfl, fun c hc => by simp [p₁, Nat.ne_of_gt hc]⟩
  have hp₁ : p₁ ∈ localLanguage Θ := hEq ▸ Or.inl hp₁_mem
  have hp₂ : p₂ ∈ localLanguage Θ := hEq ▸ Or.inr ⟨p₁, hp₁_mem, rfl⟩
  have hp₃ : p₃ ∈ localLanguage Θ := by
    intro r c
    by_cases hle : c.val ≤ 2
    · suffices p₃.window r c = p₁.window r ⟨c.val, by grind⟩ from this ▸ hp₁ r ⟨c.val, by grind⟩
      ext1 <;> simp only [window] <;> grind
    · suffices p₃.window r c = p₂.window r ⟨c.val - 1, by grind⟩ from
        this ▸ hp₂ r ⟨c.val - 1, by grind⟩
      ext1 <;> simp only [window] <;> grind
  rw [hEq] at hp₃
  rcases hp₃ with ⟨_, _, _, htail⟩ | ⟨q, ⟨hr, _, _, htail⟩, hq⟩
  · exact hab (by simpa [p₃] using htail ⟨3, Nat.lt_succ_self 3⟩ (Nat.zero_lt_succ 2))
  · have hcols : q.cols = 4 := congrArg Picture.cols hq
    have hcell := entry_eq_of_eq hq ⟨0, by grind⟩ ⟨0, by grind⟩
    have := htail ⟨3, by omega⟩ (Nat.zero_lt_succ 2)
    grind

/-! ### Squares and non-closure of `REC` under complementation -/

/-- The language of nonempty square pictures (`rows = cols ≥ 1`). -/
@[expose] def squares (α : Type u) : Set (Picture α) :=
  {p | p.IsNonempty ∧ p.rows = p.cols}

/-- The language of `n × 2n` pictures `Q ⊘ Q` consisting of two identical nonempty `n × n`
squares placed side by side. -/
@[expose] def doubleSquare (α : Type u) : Set (Picture α) :=
  {p | ∃ q : Picture α, q.IsNonempty ∧ q.rows = q.cols ∧ p = q.colConcat q rfl}

theorem doubleSquare_subset_nonemptyUniv (α : Type u) :
    doubleSquare α ⊆ nonemptyUniv α := by
  rintro _ ⟨q, hq, _, rfl⟩
  exact (isNonempty_colConcat_iff rfl).2 hq

/-- Over any finite alphabet, the language `squares α` of nonempty squares is recognizable
(`REC`) [GiammarresiRestivo1997]. -/
theorem isRecognizable_squares (α : Type u) [Finite α] : IsRecognizable (squares α) := by
  let Γ := α × Bool
  let valid (t : Tile Γ) : Prop :=
    (t.topLeft = none → t.topRight = none → t.bottomLeft = none →
      ∀ x, t.bottomRight = some x → x.2 = true) ∧
    (t.topLeft = none → t.topRight = none →
      ∀ x y, t.bottomLeft = some x → t.bottomRight = some y → y.2 = false) ∧
    (t.topLeft = none → t.bottomLeft = none →
      ∀ x y, t.topRight = some x → t.bottomRight = some y → y.2 = false) ∧
    (∀ x y, t.topLeft = some x → t.bottomRight = some y → x.2 = y.2) ∧
    (t.topRight = none → t.bottomLeft = none → t.bottomRight = none →
      ∀ x, t.topLeft = some x → x.2 = true)
  refine IsRecognizable.of_tilingOnNonempty {t | valid t} Prod.fst fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    have hdiag : ∀ r (hr : r < q.rows) c (hc : c < q.cols),
        (q.entry ⟨r, hr⟩ ⟨c, hc⟩).2 = decide (r = c) := by
      intro r
      induction r with
      | zero =>
        intro hr c
        cases c with
        | zero =>
          intro hc
          simpa using (hqw ⟨0, by omega⟩ ⟨0, by omega⟩).1
            (by grind) (by grind) (by grind) _ (by grind)
        | succ c =>
          intro hc
          simpa using (hqw ⟨0, by omega⟩ ⟨c + 1, by omega⟩).2.1
            (by grind) (by grind) _ _
            (q.bordered_interior ⟨0, hr⟩ ⟨c, by omega⟩) (q.bordered_interior ⟨0, hr⟩ ⟨c + 1, hc⟩)
      | succ r ih =>
        intro hr c
        cases c with
        | zero =>
          intro hc
          simpa using (hqw ⟨r + 1, by omega⟩ ⟨0, by omega⟩).2.2.1
            (by grind) (by grind) _ _
            (q.bordered_interior ⟨r, by omega⟩ ⟨0, hc⟩) (q.bordered_interior ⟨r + 1, hr⟩ ⟨0, hc⟩)
        | succ c =>
          intro hc
          have hstep := (hqw ⟨r + 1, by omega⟩ ⟨c + 1, by omega⟩).2.2.2.1 _ _
            (q.bordered_interior ⟨r, by omega⟩ ⟨c, by omega⟩)
            (q.bordered_interior ⟨r + 1, hr⟩ ⟨c + 1, hc⟩)
          rw [← hstep, ih (by omega) c (by omega)]; simp
    have hbr_true : (q.entry ⟨q.rows - 1, by omega⟩ ⟨q.cols - 1, by omega⟩).2 = true :=
      (hqw ⟨q.rows, by omega⟩ ⟨q.cols, by omega⟩).2.2.2.2
        (by grind) (by grind) (by grind) _ (by grind)
    have hrc := (hdiag (q.rows - 1) (by omega) (q.cols - 1) (by omega)).symm.trans hbr_true
    exact ⟨⟨hqr, hqc⟩, by grind⟩
  · rintro ⟨⟨hpr, hpc⟩, hsq⟩
    let q : Picture Γ :=
      ⟨p.rows, p.cols, p.empty_iff, fun r c => (p.entry r c, decide (r.val = c.val))⟩
    have hqr : q.rows = p.rows := rfl
    have hqc : q.cols = p.cols := rfl
    have hqe (r : Fin q.rows) (c : Fin q.cols) : (q.entry r c).2 = decide (r.val = c.val) := rfl
    exact ⟨q, fun r c => ⟨by grind, by grind, by grind,
      fun x y h1 h2 => by by_cases h : r.val = c.val <;> grind, by grind⟩, rfl⟩

/-- Over any alphabet with at least two distinct symbols, `doubleSquare α` is not recognizable
(`∉ REC`), proved by a pigeonhole seam-splicing argument [GiammarresiRestivo1997]. -/
theorem not_isRecognizable_doubleSquare (α : Type u) [Nontrivial α] :
    ¬ IsRecognizable (doubleSquare α) := by
  classical
  rintro ⟨Γ, T, hT⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have := T.finite
  have : Fintype Γ := Fintype.ofFinite Γ
  let k := Fintype.card Γ
  let n := k + 1
  have hn_pos : 0 < n := Nat.succ_pos k
  have hcard_lt : k ^ n < 2 ^ (n * n) := by
    have hk_lt : k < 2 ^ n :=
      Nat.lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (by omega))
    calc k ^ n < (2 ^ n) ^ n := Nat.pow_lt_pow_left hk_lt (Nat.ne_of_gt hn_pos)
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  let sq (f : Fin n → Fin n → Bool) : Picture α :=
    ⟨n, n, by omega, fun r c => if f r c then b else a⟩
  have hsq_mem (f : Fin n → Fin n → Bool) : (sq f).colConcat (sq f) rfl ∈ T.language := by
    rw [hT]
    exact ⟨sq f, ⟨hn_pos, hn_pos⟩, rfl, rfl⟩
  choose til htil_loc htil_map using hsq_mem
  have htil_rows (f : Fin n → Fin n → Bool) : (til f).rows = n := by
    simpa only [map_rows, colConcat_rows] using congrArg Picture.rows (htil_map f)
  have htil_cols (f : Fin n → Fin n → Bool) : (til f).cols = n + n := by
    simpa only [map_cols, colConcat_cols] using congrArg Picture.cols (htil_map f)
  let seam (f : Fin n → Fin n → Bool) : Fin n → Γ :=
    fun r => (til f).entry (r.cast (htil_rows f).symm) ⟨n, by rw [htil_cols f]; omega⟩
  have hdom_card : Fintype.card (Fin n → Fin n → Bool) = 2 ^ (n * n) := by
    simp [← pow_mul]
  have hcod_card : Fintype.card (Fin n → Γ) = k ^ n := by
    simp [k]
  obtain ⟨f, g, hfg, hseam⟩ := Fintype.exists_ne_map_eq_of_card_lt seam (by
    rw [hdom_card, hcod_card]
    exact hcard_lt)
  let tS : Picture Γ := {
    rows := n
    cols := n + n
    empty_iff := by omega
    entry := fun r c =>
      if hc : c.val < n then
        (til f).entry (r.cast (htil_rows f).symm) (c.cast (htil_cols f).symm)
      else
        (til g).entry (r.cast (htil_rows g).symm) (c.cast (htil_cols g).symm) }
  have htSr : tS.rows = n := rfl
  have htSc : tS.cols = n + n := rfl
  have hborder_side (u : Fin n → Fin n → Bool) (i : Fin (n + 2)) (j : Fin (n + n + 2))
      (hcell : ∀ (hr : 0 < i.val ∧ i.val ≤ n) (hc : 0 < j.val ∧ j.val ≤ n + n),
        tS.entry ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ =
          (til u).entry (Fin.cast (htil_rows u).symm ⟨i.val - 1, by omega⟩)
            (Fin.cast (htil_cols u).symm ⟨j.val - 1, by omega⟩)) :
      tS.bordered i j =
        (til u).bordered (i.cast (by rw [htil_rows u])) (j.cast (by rw [htil_cols u])) := by
    by_cases hmem : (0 < i.val ∧ i.val ≤ n) ∧ (0 < j.val ∧ j.val ≤ n + n)
    · rw [bordered_of_mem tS hmem.1.1 hmem.1.2 hmem.2.1 hmem.2.2,
        bordered_of_mem (til u) (by rw [Fin.val_cast]; exact hmem.1.1)
          (by rw [Fin.val_cast, htil_rows u]; exact hmem.1.2)
          (by rw [Fin.val_cast]; exact hmem.2.1)
          (by rw [Fin.val_cast, htil_cols u]; exact hmem.2.2)]
      exact congrArg some ((hcell hmem.1 hmem.2).trans
        (congrArg₂ (til u).entry (Fin.ext rfl) (Fin.ext rfl)))
    · rw [bordered_eq_none_iff.2 (by simp only [htSr, htSc]; omega),
        bordered_eq_none_iff.2 (by simp only [Fin.val_cast, htil_rows u, htil_cols u]; omega)]
  have hborder_left (i : Fin (n + 2)) (j : Fin (n + n + 2)) (hj : j.val ≤ n) :
      tS.bordered i j =
        (til f).bordered (i.cast (by rw [htil_rows f])) (j.cast (by rw [htil_cols f])) :=
    hborder_side f i j fun _ _ => by simp [tS, show j.val - 1 < n by omega]
  have hborder_right (i : Fin (n + 2)) (j : Fin (n + n + 2)) (hj : n + 1 ≤ j.val) :
      tS.bordered i j =
        (til g).bordered (i.cast (by rw [htil_rows g])) (j.cast (by rw [htil_cols g])) :=
    hborder_side g i j fun _ _ => by simp [tS, show ¬ (j.val - 1 < n) by omega]
  have hborder_seam (i : Fin (n + 2)) :
      tS.bordered i ⟨n + 1, by omega⟩ =
        (til f).bordered (i.cast (by rw [htil_rows f]))
          (Fin.cast (by rw [htil_cols f]) ⟨n + 1, by omega⟩) :=
    hborder_side f i ⟨n + 1, by omega⟩ fun hr _ => by
      simp only [tS, show ¬ (n + 1 - 1 < n) by omega, ↓reduceDIte]
      exact (congrFun hseam ⟨i.val - 1, by omega⟩).symm
  have htS_loc : tS.IsLocal T.tiles := by
    intro r c
    have hwin_side (u : Fin n → Fin n → Bool)
        (hb : ∀ (i : Fin (n + 2)) (j : Fin (n + n + 2)),
          j.val = c.val ∨ j.val = c.val + 1 →
            tS.bordered i j =
              (til u).bordered (i.cast (by rw [htil_rows u]))
                (j.cast (by rw [htil_cols u]))) :
        tS.window r c ∈ T.tiles := by
      suffices tS.window r c =
          (til u).window (r.cast (by rw [htil_rows u])) (c.cast (by rw [htil_cols u])) from
        this ▸ htil_loc u _ _
      refine Tile.ext ?_ ?_ ?_ ?_ <;> simp only [window] <;>
        exact (hb _ _ (by dsimp; omega)).trans (congrArg₂ _ (Fin.ext rfl) (Fin.ext rfl))
    by_cases hclt : c.val < n
    · exact hwin_side f fun i j hj => hborder_left i j (by omega)
    · by_cases hceq : c.val = n
      · exact hwin_side f fun i j hj =>
          hj.elim (fun h => hborder_left i j (by omega)) fun h =>
            (Fin.ext (by dsimp only; omega) : j = ⟨n + 1, by omega⟩) ▸ hborder_seam i
      · exact hwin_side g fun i j hj => hborder_right i j (by omega)
  have hcell_til (u : Fin n → Fin n → Bool) (r : Fin n) (c : Fin (n + n)) :
      T.proj ((til u).entry (r.cast (htil_rows u).symm) (c.cast (htil_cols u).symm)) =
        ((sq u).colConcat (sq u) rfl).entry r c := by
    have h := entry_eq_of_eq (htil_map u) (r.cast (htil_rows u).symm) (c.cast (htil_cols u).symm)
    exact h.trans (congrArg₂ ((sq u).colConcat (sq u) rfl).entry (Fin.ext rfl) (Fin.ext rfl))
  have htS_map : tS.map T.proj = (sq f).colConcat (sq g) rfl := by
    refine ext_nat rfl rfl fun r c hr hc => ?_
    by_cases hlt : c < n <;> simp only [Picture.map, tS, hlt, ↓reduceDIte] <;>
      simpa [colConcat, sq, hlt] using hcell_til _ ⟨r, hr⟩ ⟨c, hc⟩
  have hmem : (sq f).colConcat (sq g) rfl ∈ doubleSquare α := by
    rw [← hT, ← htS_map]
    exact ⟨tS, htS_loc, rfl⟩
  rcases hmem with ⟨q, _, hqsq, hqeq⟩
  have hqr : q.rows = n := by simpa only [colConcat_rows] using (congrArg Picture.rows hqeq).symm
  obtain ⟨h1, h2⟩ :=
    colConcat_inj_of_cols_eq (p₁ := sq f) (q₁ := sq g) rfl rfl (hqsq.symm.trans hqr).symm hqeq
  have hsq_eq : sq f = sq g := h1.trans h2.symm
  apply hfg
  funext r c
  have hcell : (sq f).entry r c = (sq g).entry r c :=
    (entry_eq_of_eq hsq_eq r c).trans (congrArg₂ (sq g).entry (Fin.ext rfl) (Fin.ext rfl))
  simp only [sq] at hcell
  cases hfr : f r c <;> cases hgr : g r c <;>
    simp only [hfr, hgr, Bool.false_eq_true, ↓reduceIte] at hcell ⊢
  · exact (hab hcell).elim
  · exact (hab hcell.symm).elim

/-! ### Complement of `doubleSquare α` belongs to `REC` -/

private theorem mem_transpose_image {L : Set (Picture α)} {p : Picture α} :
    p ∈ Picture.transpose '' L ↔ p.transpose ∈ L :=
  ⟨fun ⟨_, hq, hp⟩ => by subst hp; simpa using hq,
   fun hp => ⟨p.transpose, hp, transpose_transpose p⟩⟩

private theorem colConcatLang_width {A B : Set (Picture α)} (f : ℕ → ℕ) (Q : ℕ → ℕ → Prop)
    (hf : ∀ r, 0 < r → 0 < f r)
    (hA : A = {p : Picture α | p.IsNonempty ∧ p.cols = f p.rows})
    (hB : B = {p : Picture α | p.IsNonempty ∧ Q p.rows p.cols}) :
    colConcatLang A B =
      {p : Picture α | p.IsNonempty ∧ f p.rows < p.cols ∧ Q p.rows (p.cols - f p.rows)} := by
  subst hA
  subst hB
  ext p
  constructor
  · rintro ⟨p₁, ⟨hp₁, hc₁⟩, p₂, ⟨⟨_, hp₂c⟩, hQ⟩, hr, rfl⟩
    refine ⟨(isNonempty_colConcat_iff hr).2 hp₁,
      by simp only [colConcat_rows, colConcat_cols]; omega, ?_⟩
    simpa [colConcat_rows, colConcat_cols, hc₁, hr] using hQ
  · rintro ⟨⟨hpr, _⟩, hlt, hQ⟩
    have hfr := hf p.rows hpr
    exact ⟨sliceCols p 0 (f p.rows) hfr (by omega), ⟨⟨hpr, by simp [hfr]⟩, by simp⟩,
      sliceCols p (f p.rows) p.cols hlt le_rfl, ⟨⟨hpr, by simp; omega⟩, by simpa using hQ⟩,
      rfl, (colConcat_sliceCols_split p hfr hlt).symm⟩

private def padH (L : Set (Picture α)) : Set (Picture α) :=
  let L' := L ∪ colConcatLang (nonemptyUniv α) L
  L' ∪ colConcatLang L' (nonemptyUniv α)

private theorem isRecognizable_padH [Finite α] {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (padH L) := by
  have hU : IsRecognizable (nonemptyUniv α) := isRecognizable_nonemptyUniv_iff.2 ‹_›
  have hL' : IsRecognizable (L ∪ colConcatLang (nonemptyUniv α) L) := hL.union (hU.colConcat hL)
  exact hL'.union (hL'.colConcat hU)

private theorem mem_padH_iff {L : Set (Picture α)} (hL : L ⊆ nonemptyUniv α) {p : Picture α} :
    p ∈ padH L ↔ ∃ (a b : ℕ) (hab : a < b) (hb : b ≤ p.cols),
      sliceCols p a b hab hb ∈ L := by
  let L' := L ∪ colConcatLang (nonemptyUniv α) L
  have hL'_iff (q : Picture α) :
      q ∈ L' ↔ ∃ (a : ℕ) (ha : a < q.cols),
        sliceCols q a q.cols ha le_rfl ∈ L := by
    constructor
    · rintro (hq | ⟨q₁, _, q₂, hq₂, hr, rfl⟩)
      · have hqne := hL hq
        exact ⟨0, hqne.2, by simpa [sliceCols_zero_cols q hqne] using hq⟩
      · obtain ⟨_, hq₂c⟩ := hL hq₂
        refine ⟨q₁.cols, by simp only [colConcat_cols]; omega, ?_⟩
        convert hq₂ using 1
        refine ext_nat hr (by simp only [sliceCols_cols, colConcat_cols]; omega) fun r c _ _ => ?_
        simp only [sliceCols, colConcat, Nat.not_lt.2 (Nat.le_add_right _ _), ↓reduceDIte,
          Nat.add_sub_cancel_left]
        exact congrArg (fun i => q₂.entry i _) (Fin.ext rfl)
    · rintro ⟨a, ha, hmem⟩
      have hqr : 0 < q.rows := Nat.pos_of_ne_zero (mt q.empty_iff.1 (by omega))
      by_cases ha0 : a = 0
      · subst ha0
        exact Or.inl (by simpa [sliceCols_zero_cols q ⟨hqr, ha⟩] using hmem)
      · exact Or.inr ⟨sliceCols q 0 a (by omega) (by omega), ⟨hqr, by simp; omega⟩,
          sliceCols q a q.cols ha le_rfl, hmem, rfl,
          (colConcat_sliceCols_split q (by omega) ha).symm⟩
  constructor
  · rintro (hp | ⟨p₁, hp₁, _, _, _, rfl⟩)
    · obtain ⟨a, ha, hmem⟩ := (hL'_iff p).1 hp
      exact ⟨a, p.cols, ha, le_rfl, hmem⟩
    · obtain ⟨a, ha, hmem⟩ := (hL'_iff p₁).1 hp₁
      refine ⟨a, p₁.cols, ha, by simp only [colConcat_cols]; omega, ?_⟩
      convert hmem using 1
      refine ext_nat rfl rfl fun r c _ hc => ?_
      have hlt : a + c < p₁.cols := by simp only [sliceCols_cols] at hc; omega
      simp [sliceCols, colConcat, hlt]
  · rintro ⟨a, b, hab, hb, hmem⟩
    have hpr : 0 < p.rows := Nat.pos_of_ne_zero (mt p.empty_iff.1 (by omega))
    by_cases hbeq : b = p.cols
    · subst hbeq
      exact Or.inl ((hL'_iff p).2 ⟨a, hab, hmem⟩)
    · refine Or.inr ⟨sliceCols p 0 b (by omega) hb, ?_,
        sliceCols p b p.cols (by omega) le_rfl, ⟨hpr, by simp; omega⟩, rfl,
        (colConcat_sliceCols_split p (by omega) (by omega)).symm⟩
      refine (hL'_iff _).2 ⟨a, by simp; omega, ?_⟩
      convert hmem using 1
      refine ext_nat rfl (by simp only [sliceCols_cols]; omega) fun r c _ _ => ?_
      simp [sliceCols]

private theorem mem_padV_iff {L : Set (Picture α)} (hL : L ⊆ nonemptyUniv α) {p : Picture α} :
    p ∈ Picture.transpose '' padH (Picture.transpose '' L) ↔
      ∃ (a b : ℕ) (hab : a < b) (hb : b ≤ p.rows),
        (sliceCols p.transpose a b hab hb).transpose ∈ L := by
  rw [mem_transpose_image, mem_padH_iff fun x hx =>
    (isNonempty_transpose x).1 (hL (mem_transpose_image.1 hx))]
  simp only [transpose_cols, mem_transpose_image]

private def rowEnds (P Q : α → Prop) : Set (Picture α) :=
  {p | ∃ hp : p.IsNonempty, p.rows = 1 ∧
    P (p.entry ⟨0, hp.1⟩ ⟨0, hp.2⟩) ∧
    Q (p.entry ⟨0, hp.1⟩ ⟨p.cols - 1, Nat.sub_lt hp.2 Nat.zero_lt_one⟩)}

private theorem isLocalLanguage_rowEnds (P Q : α → Prop) :
    IsLocalLanguage (rowEnds P Q) := by
  let Θ : Set (Tile α) :=
    {t | ¬ (t.topRight.isSome ∧ t.bottomRight.isSome) ∧
      (t.bottomLeft = none → ∀ x, t.bottomRight = some x → P x) ∧
      (t.bottomRight = none → ∀ x, t.bottomLeft = some x → Q x)}
  refine IsLocalLanguage.of_eq_on_isNonempty ⟨Θ, rfl⟩ fun p hp => ?_
  constructor
  · intro hpw
    exact ⟨hp, (rows_eq_one_iff_not_vert_isSome hp).2 fun r c => (hpw r c).1,
      (hpw ⟨0, by omega⟩ ⟨0, by omega⟩).2.1 (by grind) _ (by grind),
      (hpw ⟨0, by omega⟩ ⟨p.cols, by omega⟩).2.2 (by grind) _ (by grind)⟩
  · rintro ⟨⟨hpr, hpc⟩, hr1, hP, hQ⟩ r c
    exact ⟨(rows_eq_one_iff_not_vert_isSome ⟨hpr, hpc⟩).1 hr1 r c, by grind, by grind⟩

/-- Over any finite alphabet, the complement of `doubleSquare α` in `α⁺⁺` is recognizable
(`REC`) [GiammarresiRestivo1997]. -/
theorem isRecognizable_complInNonempty_doubleSquare (α : Type u) [Finite α] :
    IsRecognizable (complInNonempty (doubleSquare α)) := by
  let L_2 := colConcatLang (squares α) (squares α)
  let L_tall := Picture.transpose '' colConcatLang (squares α) (nonemptyUniv α)
  let L_lt := squares α ∪ L_tall ∪ colConcatLang (squares α) L_tall
  let L_sq1 := colConcatLang (squares α)
    (Picture.transpose '' rowEnds (fun _ : α => True) (fun _ => True))
  let M (ab : {x : α × α // x.1 ≠ x.2}) := padH
    (L_sq1 ∩ Picture.transpose '' padH (Picture.transpose '' rowEnds (· = ab.val.1) (· = ab.val.2)))
  have hS_eq : squares α = {p : Picture α | p.IsNonempty ∧ p.cols = p.rows} :=
    Set.ext fun _ => by simp [squares, eq_comm]
  have hU_eq : nonemptyUniv α = {p : Picture α | p.IsNonempty ∧ True} :=
    Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩
  have hL2_eq : L_2 = {p : Picture α | p.IsNonempty ∧ p.cols = 2 * p.rows} :=
    (colConcatLang_width (fun r => r) (fun r c => c = r) (fun _ hr => hr) hS_eq hS_eq).trans <|
      Set.ext fun _ => ⟨fun ⟨hp, _, _⟩ => ⟨hp, by omega⟩,
        fun ⟨⟨hpr, hpc⟩, _⟩ => ⟨⟨hpr, hpc⟩, by omega, by omega⟩⟩
  have hLtall_eq : L_tall = {p : Picture α | p.IsNonempty ∧ p.cols < p.rows} :=
    Set.ext fun _ => mem_transpose_image.trans <| by
      simp [colConcatLang_width (fun r => r) (fun _ _ => True) (fun _ hr => hr) hS_eq hU_eq]
  have hLne_eq : L_lt ∪ colConcatLang L_2 (nonemptyUniv α) =
      {p : Picture α | p.IsNonempty ∧ p.cols ≠ 2 * p.rows} := by
    have hmid := colConcatLang_width (fun r => r) (fun r c => c < r) (fun _ hr => hr)
      hS_eq hLtall_eq
    have hgt := colConcatLang_width (2 * ·) (fun _ _ => True) (fun r hr => by omega) hL2_eq hU_eq
    ext p
    rw [show L_lt = squares α ∪ L_tall ∪ _ from rfl, hmid, hgt, hLtall_eq]
    simp only [squares, Set.mem_union, Set.mem_ofPred_eq, and_true]
    constructor
    · rintro (((⟨⟨hpr, hpc⟩, _⟩ | ⟨⟨hpr, hpc⟩, _⟩) | ⟨⟨hpr, hpc⟩, _, _⟩) | ⟨⟨hpr, hpc⟩, _⟩) <;>
        exact ⟨⟨hpr, hpc⟩, by omega⟩
    · rintro ⟨hp, hne⟩
      rcases lt_trichotomy p.cols p.rows with h | h | h
      · exact Or.inl (Or.inl (Or.inr ⟨hp, h⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h.symm⟩))
      · exact (Nat.lt_or_gt_of_ne hne).elim (fun hlt => Or.inl (Or.inr ⟨hp, h, by omega⟩))
          fun hgt => Or.inr ⟨hp, hgt⟩
  have hLsq1_eq : L_sq1 = {p : Picture α | p.IsNonempty ∧ p.cols = p.rows + 1} :=
    (colConcatLang_width (fun r => r) (fun _ c => c = 1) (fun _ hr => hr) hS_eq
      (Set.ext fun _ => mem_transpose_image.trans (by simp [rowEnds]))).trans <|
      Set.ext fun _ => ⟨fun ⟨hp, _, _⟩ => ⟨hp, by omega⟩, fun ⟨hp, _⟩ => ⟨hp, by omega, by omega⟩⟩
  have hM_iff (ab : {x : α × α // x.1 ≠ x.2}) (p : Picture α) :
      p ∈ M ab ↔ p.IsNonempty ∧ ∃ (r : Fin p.rows) (c : ℕ) (hc : c + p.rows < p.cols),
        p.entry r ⟨c, by omega⟩ = ab.val.1 ∧ p.entry r ⟨c + p.rows, hc⟩ = ab.val.2 := by
    have hsub : rowEnds (· = ab.val.1) (· = ab.val.2) ⊆ nonemptyUniv α := fun _ h => h.1
    rw [mem_padH_iff fun q hq => (hLsq1_eq ▸ hq.1).1]
    constructor
    · rintro ⟨c₁, c₂, hc₁₂, hc₂, hsq1, hrow⟩
      obtain ⟨r₁, r₂, hr₁₂, hr₂, _, _, ha, hb⟩ := (mem_padV_iff hsub).1 hrow
      have hc2_eq : c₂ - c₁ = p.rows + 1 := (hLsq1_eq ▸ hsq1).2
      exact ⟨⟨(hLsq1_eq ▸ hsq1).1.1, by omega⟩, ⟨r₁, by simp only [sliceCols_rows] at hr₂; omega⟩,
        c₁, by omega, by simpa [sliceCols] using ha, by simpa [sliceCols, hc2_eq] using hb⟩
    · rintro ⟨⟨hpr, _⟩, r, c, hc, ha, hb⟩
      exact ⟨c, c + (p.rows + 1), by omega, by omega,
        Eq.mpr (congrArg (_ ∈ ·) hLsq1_eq) ⟨⟨hpr, by simp⟩, by simp⟩,
        (mem_padV_iff hsub).2 ⟨r.val, r.val + 1, Nat.lt_succ_self _,
          by simp only [sliceCols_rows]; omega, ⟨by simp [sliceCols], by simp [sliceCols]⟩,
          by simp [sliceCols], by simpa [sliceCols] using ha,
          by simpa [sliceCols, Nat.add_sub_cancel_left] using hb⟩⟩
  have hcompl_eq : complInNonempty (doubleSquare α) =
      (L_lt ∪ colConcatLang L_2 (nonemptyUniv α)) ∪ (L_2 ∩ ⋃ ab, M ab) := by
    ext p
    rw [hLne_eq]
    simp only [hL2_eq, complInNonempty, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_inter_iff, Set.mem_iUnion, hM_iff]
    constructor
    · rintro ⟨⟨hpr, hpc⟩, hnot⟩
      by_cases heq : p.cols = 2 * p.rows
      · refine Or.inr ⟨⟨⟨hpr, hpc⟩, heq⟩, ?_⟩
        by_contra hall
        push Not at hall
        have hqeq : sliceCols p 0 p.rows hpr (by omega) =
            sliceCols p p.rows p.cols (by omega) le_rfl :=
          ext_nat rfl (by simp only [sliceCols_cols]; omega) fun r c hr hc => by
            simp only [sliceCols, Nat.zero_add] at hr hc ⊢
            by_contra hne
            exact hall ⟨(_, _), hne⟩ ⟨hpr, hpc⟩ ⟨r, hr⟩ c (by omega) rfl
              (congrArg (p.entry ⟨r, hr⟩) (Fin.ext (by dsimp only; omega)))
        exact hnot ⟨sliceCols p 0 p.rows hpr (by omega), ⟨hpr, by simp [hpr]⟩, by simp,
          (colConcat_sliceCols_split p hpr (by omega)).symm.trans
            (colConcat_congr rfl hqeq.symm)⟩
      · exact Or.inl ⟨⟨hpr, hpc⟩, heq⟩
    · rintro (⟨hpne, hne⟩ | ⟨⟨hpne, _⟩, ⟨⟨⟨a, b⟩, hab⟩, _, r, c, hc, ha, hb⟩⟩)
      · exact ⟨hpne, fun ⟨q, _, hsq, hq⟩ => hne (hq ▸ by simp [hsq, two_mul])⟩
      · refine ⟨hpne, fun ⟨q, _, hsq, hq⟩ => ?_⟩
        subst hq
        exact hab (by grind [Fin.val_cast])
  have hS := isRecognizable_squares α
  have hU := isRecognizable_nonemptyUniv_iff.2 ‹Finite α›
  have hT := (hS.colConcat hU).transpose
  exact hcompl_eq ▸
    (((hS.union hT).union (hS.colConcat hT)).union ((hS.colConcat hS).colConcat hU)).union
      ((hS.colConcat hS).inter <| IsRecognizable.iUnion fun _ => isRecognizable_padH <|
        (hS.colConcat (IsRecognizable.of_local (isLocalLanguage_rowEnds _ _)).transpose).inter
        (isRecognizable_padH
          (IsRecognizable.of_local (isLocalLanguage_rowEnds _ _)).transpose).transpose)

/-- Over any finite alphabet, the full complement `(doubleSquare α)ᶜ` in `α**` is recognizable
(`REC`) [GiammarresiRestivo1997]. -/
theorem isRecognizable_compl_doubleSquare (α : Type u) [Finite α] :
    IsRecognizable (doubleSquare α)ᶜ :=
  (isRecognizable_complInNonempty_doubleSquare α).of_eq_on_isNonempty fun _ hp => by
    simp [complInNonempty, hp]

/-- The class `REC` of recognizable picture languages is not closed under complementation
within `α⁺⁺` over any alphabet with at least two symbols [GiammarresiRestivo1997]. -/
theorem exists_isRecognizable_not_isRecognizable_complInNonempty
    (α : Type u) [Nontrivial α] :
    ∃ L : Set (Picture α), IsRecognizable L ∧ ¬ IsRecognizable (complInNonempty L) := by
  by_cases hfin : Finite α
  · exact ⟨complInNonempty (doubleSquare α), isRecognizable_complInNonempty_doubleSquare α, by
      simpa [complInNonempty_complInNonempty_of_subset (doubleSquare_subset_nonemptyUniv α)]
        using not_isRecognizable_doubleSquare α⟩
  · refine ⟨∅, isRecognizable_empty, ?_⟩
    have hEq : complInNonempty (∅ : Set (Picture α)) = nonemptyUniv α := by
      ext p
      simp [complInNonempty, nonemptyUniv]
    rw [hEq, isRecognizable_nonemptyUniv_iff]
    exact hfin

/-- The class `REC` of recognizable picture languages is not closed under set complementation
over any alphabet with at least two symbols [GiammarresiRestivo1997]. -/
theorem exists_isRecognizable_not_isRecognizable_compl
    (α : Type u) [Nontrivial α] :
    ∃ L : Set (Picture α), IsRecognizable L ∧ ¬ IsRecognizable Lᶜ := by
  by_cases hfin : Finite α
  · exact ⟨(doubleSquare α)ᶜ, isRecognizable_compl_doubleSquare α, by
      simpa using not_isRecognizable_doubleSquare α⟩
  · refine ⟨∅, isRecognizable_empty, ?_⟩
    simpa [isRecognizable_univ_iff] using hfin

end Cslib.Picture

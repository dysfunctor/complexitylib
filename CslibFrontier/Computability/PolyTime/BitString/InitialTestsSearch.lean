/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch.SmallBias
public import CslibFrontier.Foundations.Combinatorics.Expander.TannerCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.InitialTests
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Probability.SmallBias.Random
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sequential initial-test search and shortened Tanner check matrices

Deterministic sequential search and shortened Tanner parity-check construction from
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.1, Lemma 6.1 (pp. 40–42),
giving the executable counterpart to `Cslib.BitString.exists_initialTests`. Given `n, B ≥ 1` and
`m ≤ B * n`, `initialTestsRows m B` constructs a binary matrix `A^(0)` on `m` columns with at most
`3 * n` rows of weight at most `initialRowWeightBound B m` whose `GF(2)` kernel excludes every
nonzero vector of weight below `m / greedyRowListLength B m`, in `exp(poly(B, log(m + 2)))` bit
operations and `poly(n, m, B)` working space via `Cslib.GenericRAM.IndexFold.run`.

The parameter schedule and generic `IndexFold` search combinators live in
`CslibFrontier/Computability/PolyTime/BitString/InitialTestsSearch/Core.lean`; the small-bias
shift and local-code checkers and searchers live in
`CslibFrontier/Computability/PolyTime/BitString/InitialTestsSearch/SmallBias.lean`. This umbrella
re-exports both submodules and assembles the shortened Tanner check-matrix builder and end-to-end
Lemma 6.1 construction.

## Main definitions

* `Cslib.Complexity.InitialTestsSearch.buildShortenedTannerRows`,
  `Cslib.Complexity.InitialTestsSearch.initialTestsRows`: shortened Tanner check-matrix assembly.

## Main results

* `Cslib.Complexity.InitialTestsSearch.le_weight_of_buildShortenedTannerRows`,
  `Cslib.Complexity.InitialTestsSearch.le_mul_weight_of_buildShortenedTannerRows_params`,
  `Cslib.Complexity.InitialTestsSearch.buildShortenedTannerRows_polyTime`.
* `Cslib.Complexity.InitialTestsSearch.initialTestsRows_spec`,
  `Cslib.Complexity.InitialTestsSearch.map_ofList_initialTestsRows_spec`,
  `Cslib.Complexity.InitialTestsSearch.initialTestsRows_computableInO`,
  `Cslib.Complexity.InitialTestsSearch.initialTestsRows_computableInO_nmb`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.1, Lemma 6.1
* [R. M. Tanner, *A recursive approach to low complexity codes*][Tanner1981]
* [J. Naor, M. Naor, *Small-bias probability spaces*][NaorNaor1993]
-/

public section

namespace Cslib.Complexity.InitialTestsSearch

open Finset Cslib.BitString Cslib.GenericRAM Cslib.Probability.PMF Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev mu (m : ℕ) : ℕ := Nat.log 2 m + 1
private abbrev encMB : ℕ × ℕ ↪ List Bool := encProd encUnary encUnary
private abbrev pOf := @PolyBounded.of_polynomiallyBounded

/-! ### Shortened Tanner parity-check matrix builder -/

private def edgeEmbedding {m ell d : ℕ} (hd : 0 < d) (hm : m ≤ 2 ^ ell * d) :
    Fin m ↪ (Fin ell → Bool) × Fin d where
  toFun e := ((equivFin ell).symm ⟨e.val / d, (Nat.div_lt_iff_lt_mul hd).2 (e.isLt.trans_le hm)⟩,
    ⟨e.val % d, Nat.mod_lt e.val hd⟩)
  inj' e₁ e₂ h := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hdiv : e₁.val / d = e₂.val / d := congrArg Fin.val ((equivFin ell).symm.injective h₁)
    have hmod : e₁.val % d = e₂.val % d := congrArg Fin.val h₂
    ext
    rw [← Nat.div_add_mod e₁.val d, ← Nat.div_add_mod e₂.val d, hdiv, hmod]

/-- Construct the `2 * 2 ^ ell * c` parity-check rows of length `m` for the shortened Tanner code
([OpenAI2026ETH], Lemma 6.1, p. 42), matching `Cslib.BitString.Tanner.shortRow`. Fills entries with
`false` when `d = 0` and pads/truncates missing `shifts` or `H0` entries with `false`. -/
@[expose] def buildShortenedTannerRows (m ell d c : ℕ) (shifts H0 : List (List Bool)) :
    List (List Bool) :=
  [false, true].flatMap fun side =>
    (List.range (2 ^ ell)).flatMap fun vIdx =>
      let vBits := lowBits ell vIdx
      (List.range c).map fun i =>
        let aRow := H0.getD i []
        (List.range m).map fun e =>
          if d == 0 then false else
            let uBits := lowBits ell (e / d)
            let port := e % d
            let sBits := listRow ell 0 (shifts.getD port [])
            let endBits := if side then uBits.zipWith Bool.xor sBits else uBits
            if !(endBits.zipWith Bool.xor vBits).any id then aRow.getD port false else false

@[simp] theorem length_buildShortenedTannerRows (m ell d c : ℕ) (shifts H0 : List (List Bool)) :
    (buildShortenedTannerRows m ell d c shifts H0).length = 2 * 2 ^ ell * c := by
  rw [buildShortenedTannerRows, List.length_flatMap_of_forall_length_eq
    (k := 2 ^ ell * c) (fun _ _ => by
      rw [List.length_flatMap_of_forall_length_eq (k := c)
        (fun _ _ => by simp only [List.length_map, List.length_range]), List.length_range])]
  simp [Nat.mul_assoc]

theorem length_mem_buildShortenedTannerRows {m ell d c : ℕ} {shifts H0 : List (List Bool)}
    {row : List Bool} (hrow : row ∈ buildShortenedTannerRows m ell d c shifts H0) :
    row.length = m := by
  simp only [buildShortenedTannerRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_range, List.mem_map] at hrow
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hrow
  simp only [List.length_map, List.length_range]

private theorem xor_any_eq_false_iff {ell : ℕ} (x y : BitString ell) :
    ((List.ofFn x).zipWith Bool.xor (List.ofFn y)).any id = false ↔ x = y := by
  have hxor (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  rw [← ofFn_add, List.any_eq_false]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, id_eq,
    Bool.not_eq_true, Pi.add_apply, Bool.add_eq_xor, hxor, funext_iff]

private theorem buildRow_eq_ofFn_shortRow {m ell d c : ℕ} (hd : 0 < d) (hm : m ≤ 2 ^ ell * d)
    (shifts H0 : List (List Bool)) (side : Bool) (v : Fin (2 ^ ell)) (i : Fin c) :
    (List.range m).map (fun e =>
      if d == 0 then false else
        let uBits := lowBits ell (e / d)
        let port := e % d
        let sBits := listRow ell 0 (shifts.getD port [])
        let endBits := if side then uBits.zipWith Bool.xor sBits else uBits
        if !(endBits.zipWith Bool.xor (lowBits ell v.val)).any id then
          (H0.getD i.val []).getD port false else false) =
      List.ofFn (Tanner.shortRow (fun j : Fin d => ofList ell (shifts.getD j.val []))
        (fun r : Fin c => ofList d (H0.getD r.val []))
        (edgeEmbedding hd hm) (side, (equivFin ell).symm v, i)) := by
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
  intro e he _
  simp only [List.length_map, List.length_range] at he
  let ef : Fin m := ⟨e, he⟩
  set endPt := if side then (edgeEmbedding hd hm ef).1 +
      ofList ell (shifts.getD (edgeEmbedding hd hm ef).2.val []) else (edgeEmbedding hd hm ef).1
  have hu : lowBits ell (e / d) = List.ofFn (edgeEmbedding hd hm ef).1 :=
    lowBits_eq_ofFn_equivFin_symm _ ⟨e / d, (Nat.div_lt_iff_lt_mul hd).2 (he.trans_le hm)⟩
  have hs : listRow ell 0 (shifts.getD (e % d) []) =
      List.ofFn (ofList ell (shifts.getD (edgeEmbedding hd hm ef).2.val [])) :=
    listRow_zero ell (shifts.getD (e % d) [])
  have hend : (if side then (lowBits ell (e / d)).zipWith Bool.xor
        (listRow ell 0 (shifts.getD (e % d) [])) else lowBits ell (e / d)) = List.ofFn endPt := by
    rw [hu, hs]
    cases side <;> simp only [endPt, ↓reduceIte, Bool.false_eq_true, ofFn_add]
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, beq_false_of_ne hd.ne',
    Bool.false_eq_true, ↓reduceIte, hend, lowBits_eq_ofFn_equivFin_symm _ v, Tanner.shortRow]
  change (if !((List.ofFn endPt).zipWith Bool.xor (List.ofFn ((equivFin ell).symm v))).any id then
      (H0.getD i.val []).getD (e % d) false else false) =
    if endPt = (equivFin ell).symm v then ofList d (H0.getD i.val []) (edgeEmbedding hd hm ef).2
      else false
  by_cases heq : endPt = (equivFin ell).symm v
  · rw [(xor_any_eq_false_iff _ _).2 heq]
    simp only [heq, Bool.not_false, ↓reduceIte]
    rfl
  · rw [Bool.eq_true_of_not_eq_false fun h => heq ((xor_any_eq_false_iff _ _).1 h)]
    simp only [heq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem count_true_mem_buildShortenedTannerRows_le {m ell d c : ℕ} (hd : 0 < d)
    (hm : m ≤ 2 ^ ell * d) {shifts H0 : List (List Bool)} {row : List Bool}
    (hrow : row ∈ buildShortenedTannerRows m ell d c shifts H0) : row.count true ≤ d := by
  simp only [buildShortenedTannerRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_range, List.mem_map] at hrow
  obtain ⟨side, _, vIdx, hv, i, hi, rfl⟩ := hrow
  rw [buildRow_eq_ofFn_shortRow hd hm shifts H0 side ⟨vIdx, hv⟩ ⟨i, hi⟩, count_true_ofFn]
  exact Tanner.weight_shortRow_le _ _ _ _

/-- Distance transfer from `Tanner.le_weight_of_shortRow` for `d ≥ 1`, `0 < maxBiasDen`. -/
theorem le_weight_of_buildShortenedTannerRows {m ell d c maxBiasNum maxBiasDen h : ℕ}
    [NeZero d] (hden : 0 < maxBiasDen) (hm : m ≤ 2 ^ ell * d) {shifts H0 : List (List Bool)}
    (hshifts : checkSmallBiasShifts ell d maxBiasNum maxBiasDen shifts = true)
    (hH0 : checkLocalCodeDistance c d (h + 1) H0 = true) {z : Fin m → Bool} (hz0 : z ≠ 0)
    (hz : ∀ row ∈ buildShortenedTannerRows m ell d c shifts H0, ofList m row ⬝ᵥ z = false) :
    ((h + 1 : ℕ) : ℝ) * ((h + 1 : ℕ) - ((maxBiasNum : ℝ) / maxBiasDen) * d) * 2 ^ ell ≤
      d * weight z := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdenR : (0 : ℝ) < maxBiasDen := by exact_mod_cast hden
  have hs := ((checkSmallBiasShifts_eq_true_iff hden shifts).1 hshifts).2.2
  have hA := ((checkLocalCodeDistance_eq_true_iff c d (h + 1) H0).1 hH0).2.2
  refine Tanner.le_weight_of_shortRow (fun j : Fin d => ofList ell (shifts.getD j.val []))
    (by positivity) hs (fun i : Fin c => ofList d (H0.getD i.val []))
    (fun w hw0 hker => Nat.lt_of_succ_le (hA w hw0 hker)) (edgeEmbedding hd hm) ?_ hz0
  rintro ⟨side, u, i⟩
  let v : Fin (2 ^ ell) := equivFin ell u
  have hrow := hz _ (by
    simp only [buildShortenedTannerRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_range, List.mem_map]
    exact ⟨side, by cases side <;> decide, v.val, v.isLt, i.val, i.isLt, rfl⟩)
  rwa [buildRow_eq_ofFn_shortRow hd hm shifts H0 side v i, ofList_ofFn,
    (equivFin ell).symm_apply_apply u] at hrow

/-- Specialization of `buildShortenedTannerRows` to Lemma 6.1 (`1 ≤ n, m, B`, `m ≤ B * n`). -/
theorem le_mul_weight_of_buildShortenedTannerRows_params {n m B : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B) (hmn : m ≤ B * n) {shifts H0 : List (List Bool)}
    (hshifts : checkSmallBiasShifts (ellG m B) (dG m B) 1 (biasDen m B) shifts = true)
    (hH0 : checkLocalCodeDistance (cG m B) (dG m B) (hDist m B + 1) H0 = true) :
    let rows := buildShortenedTannerRows m (ellG m B) (dG m B) (cG m B) shifts H0
    rows.length ≤ 3 * n ∧
      (∀ row ∈ rows, row.length = m ∧ row.count true ≤ initialRowWeightBound B m) ∧
      ∀ z : Fin m → Bool, z ≠ 0 →
        (∀ row ∈ rows, ofList m row ⬝ᵥ z = false) → m ≤ greedyRowListLength B m * weight z := by
  have hd : 0 < dG m B := dG_pos hm hB
  have : NeZero (dG m B) := ⟨hd.ne'⟩
  have hqd : m ≤ 2 ^ ellG m B * dG m B := le_qG_mul_dG hm hB
  have hden : 0 < biasDen m B := by
    unfold biasDen
    positivity
  refine ⟨(length_buildShortenedTannerRows _ _ _ _ _ _).le.trans
      (two_mul_qG_mul_cG_le_three_mul hn hm hB hmn),
    fun row hrow => ⟨length_mem_buildShortenedTannerRows hrow,
      (count_true_mem_buildShortenedTannerRows_le hd hqd hrow).trans (Nat.min_le_right _ _)⟩,
    fun z hz0 hz => ?_⟩
  have htan := le_weight_of_buildShortenedTannerRows hden hqd hshifts hH0 hz0 hz
  set D : ℝ := 100 * (B : ℝ) * (mu m : ℝ)
  have hM : 0 < D := by positivity
  have hh_ge : (dG m B : ℝ) / D ≤ ((hDist m B + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hM]
    dsimp only [D, mu]
    exact_mod_cast dG_le_hDist_succ_mul hm hB
  have hdiff_ge : (dG m B : ℝ) / (2 * D) ≤
      ((hDist m B + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) / (biasDen m B : ℝ) * (dG m B : ℝ) := by
    have : ((1 : ℕ) : ℝ) / (biasDen m B : ℝ) * (dG m B : ℝ) = (dG m B : ℝ) / (2 * D) := by
      dsimp only [D]
      unfold biasDen mu
      push_cast
      ring
    have : (dG m B : ℝ) / D = 2 * ((dG m B : ℝ) / (2 * D)) := by ring
    linarith
  have hd0 : 0 ≤ (dG m B : ℝ) / D := by positivity
  have hmulP := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (mul_le_mul hh_ge hdiff_ge (by positivity) (hd0.trans hh_ge)) (by positivity)).trans htan)
    (by unfold greedyRowListLength; positivity : (0 : ℝ) ≤ greedyRowListLength B m)
  have hP_ident : ((dG m B : ℝ) / D) * ((dG m B : ℝ) / (2 * D)) * 2 ^ ellG m B *
      (greedyRowListLength B m : ℝ) = (dG m B : ℝ) * ((qG m B * dG m B : ℕ) : ℝ) := by
    dsimp only [D]
    unfold greedyRowListLength qG mu
    push_cast
    field_simp
    ring
  rw [hP_ident] at hmulP
  have := le_of_mul_le_mul_left (hmulP.trans_eq ((mul_right_comm _ _ _).trans (mul_assoc _ _ _)))
    (by exact_mod_cast hd : (0 : ℝ) < dG m B)
  exact (le_qG_mul_dG hm hB).trans (by exact_mod_cast this)

/-- Plain polynomial-time certificate for `buildShortenedTannerRows` when `2 ^ ell ≤ bound`. -/
theorem buildShortenedTannerRows_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m ell d c bound : α → ℕ} {shifts H0 : α → List (List Bool)}
    (hm : ComputableInPolyTime m encIn encUnary) (hell : ComputableInPolyTime ell encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hshifts : ComputableInPolyTime shifts encIn (encList encBits))
    (hH0 : ComputableInPolyTime H0 encIn (encList encBits)) (hle : ∀ a, 2 ^ ell a ≤ bound a) :
    ComputableInPolyTime
      (fun a => buildShortenedTannerRows (m a) (ell a) (d a) (c a) (shifts a) (H0 a))
      encIn (encList encBits) := by
  have hq : ComputableInPolyTime (fun a => 2 ^ ell a) encIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hell) hbound hle
  have hside (side : Bool) : ComputableInPolyTime
      (fun a => (List.range (2 ^ ell a)).flatMap fun vIdx =>
        let vBits := lowBits (ell a) vIdx
        (List.range (c a)).map fun i =>
          let aRow := (H0 a).getD i []
          (List.range (m a)).map fun e =>
            if d a == 0 then false else
              let uBits := lowBits (ell a) (e / d a)
              let port := e % d a
              let sBits := listRow (ell a) 0 ((shifts a).getD port [])
              let endBits := if side then uBits.zipWith Bool.xor sBits else uBits
              if !(endBits.zipWith Bool.xor vBits).any id then aRow.getD port false else false)
      encIn (encList encBits) := by
    polytime
  refine ((hside false).listAppend' (hside true)).of_enc_eq fun a => ?_
  simp only [buildShortenedTannerRows, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-! ### Unconditional Lemma 6.1 initial-tests assembly and native resource bounds -/

private theorem exists_shifts_params {m B : ℕ} [NeZero (dG m B)] (hB : 1 ≤ B) :
    ∃ s : Fin (dG m B) → Fin (ellG m B) → Bool,
      IsSmallBias ((1 : ℝ) / biasDen m B) ((uniformOfFintype (Fin (dG m B))).map s) := by
  rcases Nat.eq_zero_or_pos (ellG m B) with h0 | hpos
  · exact ⟨fun _ => 0, fun _ ⟨i, _⟩ => absurd i.isLt (by omega)⟩
  · have hdenR : (0 : ℝ) < biasDen m B := by
      unfold biasDen
      positivity
    refine exists_isSmallBias_map_of_exp_lt (ι := Fin (ellG m B)) (d := dG m B) (by positivity) ?_
    have hexp : ((1 : ℝ) / biasDen m B) ^ 2 * (dG m B : ℝ) / 2 = 4 * (mu m : ℝ) := by
      rw [dG_eq_of_ellG_pos hpos]
      unfold initialRowWeightBound biasDen mu
      push_cast
      field_simp
      ring
    rw [Fintype.card_fin, hexp, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
    have hell_mu := ellG_le_log_add_one m B
    have h8 : (2 : ℝ) * 2 ^ ellG m B ≤ (8 : ℝ) ^ mu m := by
      rw [← pow_succ', show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by dsimp only [mu]; omega)
    have he4 : (8 : ℝ) < Real.exp 4 := by
      linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) * (mu m : ℝ) = (mu m : ℝ) * 4 by ring, Real.exp_natCast_mul]
    exact h8.trans_lt (pow_lt_pow_left₀ he4 (by norm_num) (Nat.succ_ne_zero _))

private theorem exists_localMatrix_params {m B : ℕ} (hm : 1 ≤ m) (hB : 1 ≤ B) :
    ∃ A : Fin (cG m B) → Fin (dG m B) → Bool,
      ∀ w : Fin (dG m B) → Bool, w ≠ 0 → (∀ i, A i ⬝ᵥ w = false) → hDist m B + 1 ≤ weight w := by
  suffices hball : #{w : Fin (dG m B) → Bool | w ≠ 0 ∧ weight w ≤ hDist m B} < 2 ^ cG m B by
    obtain ⟨A, hA⟩ := exists_forall_weight_le hball
    exact ⟨A, fun w hw0 hker => by_contra fun hlt => by
      obtain ⟨i, hi⟩ := hA w hw0 (by omega)
      exact Bool.false_ne_true ((hker i).symm.trans hi)⟩
  have hd_lt : dG m B < 2 ^ mu m :=
    (Nat.min_le_left _ _).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
  have hmu_h : mu m * hDist m B < cG m B := by
    have hc_ge : dG m B ≤ cG m B * (8 * B) := by
      rw [cG, ← Nat.ceilDiv_eq_add_pred_div]
      exact Nat.le_ceilDiv_mul (by omega)
    have hle := Nat.mul_div_le (dG m B + 100 * B * mu m - 1) (100 * B * mu m)
    rw [← hDist_succ_eq hm hB, Nat.mul_add, mul_one] at hle
    have hpos := dG_pos hm hB
    have hlt : 100 * B * (mu m * hDist m B) < 8 * B * cG m B := by
      rw [← mul_assoc, mul_comm (8 * B)]
      omega
    exact Nat.lt_of_mul_lt_mul_left (a := 8 * B)
      ((Nat.mul_le_mul_right _ (by omega : 8 * B ≤ 100 * B)).trans_lt hlt)
  calc #{w : Fin (dG m B) → Bool | w ≠ 0 ∧ weight w ≤ hDist m B}
      ≤ #{w : Fin (dG m B) → Bool | weight w ≤ hDist m B} :=
        card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.2⟩
    _ ≤ (dG m B + 1) ^ hDist m B := card_filter_weight_le_le (dG m B) (hDist m B)
    _ ≤ (2 ^ mu m) ^ hDist m B := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ (mu m * hDist m B) := (Nat.pow_mul 2 (mu m) (hDist m B)).symm
    _ < 2 ^ cG m B := Nat.pow_lt_pow_right (by decide) hmu_h

/-- Deterministic Lemma 6.1 construction of the initial parity-check matrix `A^(0)` via
`findSmallBiasShifts`, `findLocalCheckMatrix`, and `buildShortenedTannerRows`. Returns `[]` in the
degenerate cases `m = 0` or `B = 0`. -/
@[expose] def initialTestsRows (m B : ℕ) : List (List Bool) :=
  buildShortenedTannerRows m (ellG m B) (dG m B) (cG m B)
    (findSmallBiasShifts (ellG m B) (dG m B) 1 (biasDen m B))
    (findLocalCheckMatrix (cG m B) (dG m B) (hDist m B + 1))

/-- Unconditional correctness of `initialTestsRows` ([OpenAI2026ETH], 6.1) for `1 ≤ n, B` and
`m ≤ B * n`. -/
theorem initialTestsRows_spec {n m B : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) (hmn : m ≤ B * n) :
    let rows := initialTestsRows m B
    rows.length ≤ 3 * n ∧
      (∀ row ∈ rows, row.length = m ∧ row.count true ≤ initialRowWeightBound B m) ∧
      ∀ z : Fin m → Bool, z ≠ 0 →
        (∀ row ∈ rows, ofList m row ⬝ᵥ z = false) → m ≤ greedyRowListLength B m * weight z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hc0 : cG 0 B = 0 := by
      simp only [cG, dG, Nat.zero_min, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    have hnil : initialTestsRows 0 B = [] := List.eq_nil_of_length_eq_zero
      (by rw [initialTestsRows, length_buildShortenedTannerRows, hc0, mul_zero])
    simp [hnil]
  · have hd := dG_pos hm hB
    have : NeZero (dG m B) := ⟨hd.ne'⟩
    have hden : 0 < biasDen m B := by
      unfold biasDen
      positivity
    exact le_mul_weight_of_buildShortenedTannerRows_params hn hm hB hmn
      ((isSmallBias_findSmallBiasShifts (maxBiasNum := 1) hden
        (by simpa only [Nat.cast_one] using exists_shifts_params hB)).1)
      ((weight_le_of_findLocalCheckMatrix (exists_localMatrix_params hm hB)).1)

/-- Executable witness matching `Cslib.BitString.exists_initialTests` for `1 ≤ n, B` and
`m ≤ B * n`. -/
theorem map_ofList_initialTestsRows_spec {n m B : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) (hmn : m ≤ B * n) :
    let rows := (initialTestsRows m B).map (ofList m)
    rows.length ≤ 3 * n ∧ (∀ r ∈ rows, weight r ≤ initialRowWeightBound B m) ∧
      ∀ z : Fin m → Bool, z ≠ 0 →
        (∀ r ∈ rows, r ⬝ᵥ z = false) → m ≤ greedyRowListLength B m * weight z := by
  obtain ⟨hlen, hrows, hdist⟩ := initialTestsRows_spec hn hB hmn
  refine ⟨by simpa only [List.length_map] using hlen, fun r hr => ?_,
    fun z hz0 hz => hdist z hz0 fun row hmem => hz _ (List.mem_map.mpr ⟨row, hmem, rfl⟩)⟩
  obtain ⟨row, hmem, rfl⟩ := List.mem_map.mp hr
  rw [← count_true_ofFn, ofFn_ofList (hrows row hmem).1]
  exact (hrows row hmem).2

/-- Real division corollary `(m : ℝ) / greedyRowListLength B m ≤ weight z` for `1 ≤ n, B` and
`m ≤ B * n`. -/
theorem div_greedyRowListLength_le_weight_of_initialTestsRows {n m B : ℕ} (hn : 1 ≤ n)
    (hB : 1 ≤ B) (hmn : m ≤ B * n) {z : Fin m → Bool} (hz0 : z ≠ 0)
    (hz : ∀ row ∈ initialTestsRows m B, ofList m row ⬝ᵥ z = false) :
    (m : ℝ) / (greedyRowListLength B m : ℝ) ≤ (weight z : ℝ) := by
  have hP : (0 : ℝ) < greedyRowListLength B m := by
    unfold greedyRowListLength
    positivity
  rw [div_le_iff₀ hP, mul_comm]
  exact_mod_cast (initialTestsRows_spec hn hB hmn).2.2 z hz0 hz

private theorem mul_two_pow_succ_le (a b : ℕ) : (2 ^ a + 1) * (2 ^ b + 1) ≤ 4 * 2 ^ (a + b) := by
  have := @Nat.one_le_two_pow a
  have := @Nat.one_le_two_pow b
  rw [Nat.pow_add]
  nlinarith

private theorem linear_mb_le_two_pow (m B : ℕ) :
    2 * m + 2 + B ≤ 2 ^ (B + Nat.log 2 (m + 2) + 4) := by
  set X := B + Nat.log 2 (m + 2)
  have hm : m + 2 < 2 ^ (X + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [X]; omega))
  have hB : B < 2 ^ (X + 1) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [X]; omega))
  have : 2 ^ (X + 4) = 8 * 2 ^ (X + 1) := by ring
  omega

private theorem exists_pow_of_polyBounded_mb {u : ℕ × ℕ → ℕ}
    (hu : PolyBounded (fun p => (encMB p).length) u) :
    ∃ E : ℕ × ℕ → ℕ, PolyBounded (fun p => p.2 + Nat.log 2 (p.1 + 2)) E ∧ ∀ p, u p ≤ 2 ^ E p := by
  obtain ⟨c, d, hle⟩ := hu.exists_le
  refine ⟨fun p => c + d * (p.2 + Nat.log 2 (p.1 + 2) + 4), by growth_poly, fun p => ?_⟩
  have hlen : (encMB p).length + 1 = 2 * p.1 + 2 + p.2 := by enc_len [encMB]
  rw [Nat.pow_add]
  refine (hle p).trans (Nat.mul_le_mul Nat.lt_two_pow_self.le ?_)
  rw [Nat.mul_comm, Nat.pow_mul, hlen]
  exact Nat.pow_le_pow_left (linear_mb_le_two_pow p.1 p.2) d

/-- Native `ComputableInOWithOutput` certificate for `initialTestsRows` on unary `(m, B)`, proving
pure
`2 ^ q (B + Nat.log 2 (m + 2))` time and `S (m + B)` space. -/
theorem initialTestsRows_computableInO :
    ∃ q S : ℕ → ℕ, Cslib.PolynomiallyBounded q ∧ Cslib.PolynomiallyBounded S ∧
      ComputableInOWithOutput (fun p : ℕ × ℕ => initialTestsRows p.1 p.2)
        (encProd encUnary encUnary) (encList encBits)
        (fun p => 2 ^ q (p.2 + Nat.log 2 (p.1 + 2))) (fun p => S (p.1 + p.2)) := by
  let lenMB (p : ℕ × ℕ) : ℕ := (encMB p).length
  let X (p : ℕ × ℕ) : ℕ := p.2 + Nat.log 2 (p.1 + 2)
  have hm_mb := fst encUnary encUnary
  have hB_mb := snd encUnary encUnary
  obtain ⟨cSh, hSh0⟩ := findSmallBiasShifts_cert (encIn := encMB)
    (fun p => ellG p.1 p.2) (fun p => dG p.1 p.2) (fun _ => 1) (fun p => biasDen p.1 p.2)
    (ellG_polyTime hm_mb hB_mb) (dG_polyTime hm_mb hB_mb) (.const 1)
    (unary_to_binary.comp (biasDen_polyTime hm_mb hB_mb))
  obtain ⟨cLo, hLo0⟩ := findLocalCheckMatrix_cert (encIn := encMB)
    (fun p => cG p.1 p.2) (fun p => dG p.1 p.2) (fun p => hDist p.1 p.2 + 1)
    (cG_polyTime hm_mb hB_mb) (dG_polyTime hm_mb hB_mb)
    (unary_add' (hDist_polyTime hm_mb hB_mb) (.const 1))
  have hSh : cSh.ExpTimePolySpace (fun p => dG p.1 p.2 * ellG p.1 p.2 + ellG p.1 p.2) :=
    hSh0.mono_const 4 fun _ => mul_two_pow_succ_le _ _
  have hLo : cLo.ExpTimePolySpace (fun p => cG p.1 p.2 * dG p.1 p.2 + dG p.1 p.2) :=
    hLo0.mono_const 4 fun _ => mul_two_pow_succ_le _ _
  have hMid1 := fst encMB (encProd (encList encBits) (encList encBits))
  have hMid2 := snd encMB (encProd (encList encBits) (encList encBits))
  have hm_mid := hm_mb.comp' hMid1
  have hB_mid := hB_mb.comp' hMid1
  have hBuild := buildShortenedTannerRows_polyTime hm_mid (ellG_polyTime hm_mid hB_mid)
    (dG_polyTime hm_mid hB_mid) (cG_polyTime hm_mid hB_mid)
    (unary_add' (unary_mul' (.const 2) hm_mid) (.const 1))
    ((fst (encList encBits) (encList encBits)).comp' hMid2)
    ((snd (encList encBits) (encList encBits)).comp' hMid2)
    (fun ((m, B), _) => qG_le_two_mul_add_one m B)
  have hFull : NativeCertificate.ExpTimePolySpace _ _ :=
    NativeCertificate.FactorTimePolySpace.congr
      (((NativeCertificate.expTimePolySpace_ofPolyTime (of_eq fun _ => rfl) (fun _ => 0)).prod
        (hSh.prod hLo)).comp_ofPolyTime hBuild)
      (f' := fun p : ℕ × ℕ => initialTestsRows p.1 p.2) fun _ => rfl
  obtain ⟨e, hcFull⟩ := hFull.computableInO
  have hpM : Cslib.PolynomiallyBounded (fun n => (n + 1) ^ e) :=
    (Cslib.PolynomiallyBounded.id.add (.const 1)).pow e
  have hLenSum : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) lenMB :=
    (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)).mono fun p => by
      enc_len [lenMB, encMB]
  obtain ⟨S, hS_poly, hSpace⟩ := (pOf lenMB hpM).comp hLenSum
  obtain ⟨Ep, hEpP, hEp⟩ := exists_pow_of_polyBounded_mb (pOf lenMB hpM)
  have hB_X : PolyBounded X Prod.snd := PolyBounded.self.mono fun _ => by
    dsimp only [X]
    omega
  have hmu_X : PolyBounded X (fun p => mu p.1) :=
    (PolyBounded.self.add (.const 1)).mono fun p => by
      have := Nat.add_le_add_right (Nat.log_mono_right (by omega : p.1 ≤ p.1 + 2) (b := 2)) 1
      dsimp only [X, mu] at this ⊢
      omega
  have hdG_X : PolyBounded X (fun p => dG p.1 p.2) := by
    growth_poly [fun p : ℕ × ℕ => Nat.min_le_right (64 * p.1) (initialRowWeightBound p.1 p.2)]
  obtain ⟨q, hq_poly, hEq⟩ := (show PolyBounded X
      (fun p => dG p.1 p.2 * ellG p.1 p.2 + ellG p.1 p.2 +
        (cG p.1 p.2 * dG p.1 p.2 + dG p.1 p.2) + Ep p) by
    growth_poly [ellG_le_log_add_one, cG_le_dG_add_one])
  refine ⟨q, S, hq_poly, hS_poly, hcFull.mono_le (fun p => ?_) hSpace⟩
  refine (Nat.mul_le_mul_left _ (hEp p)).trans ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by
    have := hEq p
    dsimp only [X] at this ⊢
    omega)

/-- Triple-input `(n, m, B)` form of `initialTestsRows_computableInO` on unary `(n, m, B)`,
proving `n + 2 ^ q (B + Nat.log 2 (m + 2))` time (where `+ n` scans past the unary `n` prefix on
the input tape) and `S (n + m + B)` space. -/
theorem initialTestsRows_computableInO_nmb :
    ∃ q S : ℕ → ℕ, Cslib.PolynomiallyBounded q ∧ Cslib.PolynomiallyBounded S ∧
      ComputableInOWithOutput (fun ((_n, m, B) : ℕ × ℕ × ℕ) => initialTestsRows m B)
        (encProd encUnary (encProd encUnary encUnary)) (encList encBits)
        (fun (n, m, B) => n + 2 ^ q (B + Nat.log 2 (m + 2))) (fun (n, m, B) => S (n + m + B)) := by
  obtain ⟨q, S, hq, hS, hcomp⟩ := initialTestsRows_computableInO
  let encNMB := encProd encUnary encMB
  let sz : ℕ × ℕ × ℕ → ℕ | (n, m, B) => n + m + B
  let cRes := (NativeCertificate.mk _ _ hcomp).comp
    (NativeCertificate.linear (ComputableInOWithOutput.snd encUnary encMB))
  have hLenNMB : PolyBounded sz (fun p => (encNMB p).length) :=
    (((PolyBounded.const 4).mul PolyBounded.self).add (.const 3)).mono fun (n, m, B) => by
      enc_len [sz, encNMB, encMB]
  obtain ⟨S', hS', hSpace⟩ := hLenNMB.add ((pOf id hS).comp ((PolyBounded.self (size := sz)).mono
    (u := fun (_n, m, B) => m + B) fun (_, _, _) => by
      dsimp only [sz]
      omega))
  let q' (X : ℕ) : ℕ := q X + (X + 5)
  refine ⟨q', S', hq.add (.add .id (.const 5)), hS',
    cRes.computes.mono 2 (fun (n, m, B) => ?_) fun (n, m, B) => ?_⟩
  · change (encNMB (n, m, B)).length + 2 ^ q (B + Nat.log 2 (m + 2)) ≤
      2 * (n + 2 ^ q' (B + Nat.log 2 (m + 2)) + 1)
    set X := B + Nat.log 2 (m + 2)
    have hlen : (encNMB (n, m, B)).length = 2 * n + (2 * m + 2 + B) := by
      enc_len [encNMB, encMB]
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : X + 4 ≤ q X + (X + 4))
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q X ≤ q X + (X + 4))
    have h3 : 2 ^ q' X = 2 * 2 ^ (q X + (X + 4)) := by
      dsimp only [q']
      ring
    have hmb : 2 * m + 2 + B ≤ 2 ^ (X + 4) := linear_mb_le_two_pow m B
    omega
  · change (encNMB (n, m, B)).length + S (m + B) ≤ 2 * (S' (n + m + B) + 1)
    have hs : (encNMB (n, m, B)).length + S (m + B) ≤ S' (n + m + B) := hSpace (n, m, B)
    omega

end Cslib.Complexity.InitialTestsSearch

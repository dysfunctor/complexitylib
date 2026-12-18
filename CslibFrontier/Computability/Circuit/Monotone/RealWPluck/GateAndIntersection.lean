/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact `k`-ary Weighted-Max Gate Identity and Intersection Counting

Proves the two deterministic combinatorial pillars underlying weighted-max spread plucking
(`WPluck`) for fan-in-`k` monotone real circuits, extending Razborov's approximation method
[Razborov1985] and robust-sunflower circuit lower bounds [CavalarKumarRossman2022]:

1. **Exact `k`-ary weighted-max gate identity (`lemma1_kary_gate_identity`):** combining `k`
   tropical weighted-max families `F_1, ..., F_k` through any coordinatewise non-decreasing
   real gate `φ : ℝ^k → ℝ` via `WeightedFamily.combine` evaluates pointwise to
   `φ(F_{F_1}(x), ..., F_{F_k}(x))` with zero error.
2. **Intersection-counting and potential bounds (`lemma3_fanin2_intersection`,
   `lemma3_fanink_intersection`):** for `r`-unspread families of width at most `ℓ`, bounds every
   cardinality layer `sizeLayer` and the total-size potential `familyPotential` of the pairwise
   union family `pairUnionFamily` and the `k`-ary union family `kUnionFamily` via the recursive
   coefficients `interBoundA`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.lemma1_kary_gate_identity`: exact pointwise evaluation
  identity `(WeightedFamily.combine k φ F).eval x = φ (fun i => (F i).eval x)`.
* `Cslib.Circuits.Monotone.RealWPluck.lemma3_fanin2_intersection`: fan-in-2 layer cardinality
  and width-`≤ ℓ` potential bounds for the pairwise union of two `r`-unspread families.
* `Cslib.Circuits.Monotone.RealWPluck.lemma3_fanink_intersection`: general fan-in-`k` layer
  cardinality, recursive coefficient `interBoundA`, and width-`≤ ℓ` potential bounds.

## References

* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Exact `k`-ary weighted-max gate identity -/

/-- **Exact `k`-ary Weighted-Max Gate Identity.**
For any `k : ℕ`, any coordinatewise non-decreasing `φ : ℝ^k → ℝ`, any weighted families
`F_1, ..., F_k` on `U`, and every `x ⊆ U`,
`F_{⋆_φ(F_1, ..., F_k)}(x) = φ(F_{F_1}(x), ..., F_{F_k}(x))`. -/
theorem lemma1_kary_gate_identity {U : Type*} [DecidableEq U]
    {k : ℕ} (φ : (Fin k → ℝ) → ℝ) (hφ : IsMonotoneGate k φ)
    (F : Fin k → WeightedFamily U) (x : Finset U) :
    (WeightedFamily.combine k φ F).eval x = φ (fun i => (F i).eval x) := by
  let piF := Fintype.piFinset (fun i : Fin k => (F i).dom)
  apply le_antisymm
  · refine (WeightedFamily.combine k φ F).eval_le_iff.mpr fun T hTdom hTx => ?_
    obtain ⟨ts₀, hts₀_mem, hts₀_eq⟩ := Finset.mem_image.mp hTdom
    let S := piF.filter (fun ts => Finset.biUnion Finset.univ ts = T)
    have hne : S.Nonempty := ⟨ts₀, Finset.mem_filter.mpr ⟨hts₀_mem, hts₀_eq⟩⟩
    rw [show (WeightedFamily.combine k φ F).weight T =
        S.sup' hne (fun ts => φ (fun i => (F i).weight (ts i))) by
      simp only [WeightedFamily.combine, piF, S, hne, ↓reduceDIte]]
    refine Finset.sup'_le _ _ fun ts hts => hφ _ _ fun i => ?_
    obtain ⟨hts_pi, hts_bi⟩ := Finset.mem_filter.mp hts
    exact (F i).le_eval (Fintype.mem_piFinset.mp hts_pi i)
      ((Finset.subset_biUnion_of_mem ts (Finset.mem_univ i)).trans (hts_bi.trans_subset hTx))
  · choose ts hts_dom hts_sub hts_eq using fun i => (F i).exists_eq_eval x
    let T := Finset.biUnion Finset.univ ts
    have hts_pi : ts ∈ piF := Fintype.mem_piFinset.mpr hts_dom
    let S := piF.filter (fun ts' => Finset.biUnion Finset.univ ts' = T)
    have hts_S : ts ∈ S := Finset.mem_filter.mpr ⟨hts_pi, rfl⟩
    have hne : S.Nonempty := ⟨ts, hts_S⟩
    have h1 : φ (fun i => (F i).eval x) ≤ (WeightedFamily.combine k φ F).weight T := by
      rw [show (fun i => (F i).eval x) = fun i => (F i).weight (ts i) from funext hts_eq,
        show (WeightedFamily.combine k φ F).weight T =
          S.sup' hne (fun ts' => φ (fun i => (F i).weight (ts' i))) by
          simp only [WeightedFamily.combine, piF, S, hne, ↓reduceDIte]]
      exact Finset.le_sup' (f := fun ts' => φ (fun i => (F i).weight (ts' i))) hts_S
    exact h1.trans ((WeightedFamily.combine k φ F).le_eval
      (Finset.mem_image.mpr ⟨ts, hts_pi, rfl⟩) (Finset.biUnion_subset.mpr fun i _ => hts_sub i))

/-! ### Layer-cardinality and union-family counting helpers -/

private lemma unspread_filter_card_le {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 ≤ r) {D : Finset (Finset U)} (hD : IsUnspread r ℓ D)
    (K : Finset U) (s : ℕ) :
    ((D.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) ≤ r ^ (s - K.card) := by
  by_cases hmid : K.card < s ∧ s ≤ ℓ
  · exact (hD.right K s hmid.1 hmid.2).le
  · by_cases heq : s = K.card
    · subst heq
      have hsub : D.filter (fun T => T.card = K.card ∧ K ⊆ T) ⊆ {K} := fun T hT => by
        obtain ⟨_, hcard, hKT⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hKT hcard.le).symm
      rw [Nat.sub_self, pow_zero]
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton K)
    · have hempty : D.filter (fun T => T.card = s ∧ K ⊆ T) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun T hT ⟨hcard, hKT⟩ => by
          have := hD.left T hT
          have := Finset.card_le_card hKT
          omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact pow_nonneg hr _

private lemma card_sizeLayer_unspread {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 ≤ r) {D : Finset (Finset U)} (hD : IsUnspread r ℓ D) (t : ℕ) :
    ((sizeLayer D t).card : ℝ) ≤ (interBoundA ℓ 1 t : ℝ) * r ^ t := by
  rw [interBoundA_one]
  split_ifs with ht
  · simp only [Nat.cast_one, one_mul]
    have hEq : sizeLayer D t = D.filter (fun T => T.card = t ∧ (∅ : Finset U) ⊆ T) := by
      ext T; simp only [mem_sizeLayer, Finset.mem_filter, Finset.empty_subset, and_true]
    simpa only [hEq, Finset.card_empty, Nat.sub_zero] using unspread_filter_card_le hr hD ∅ t
  · have hempty : sizeLayer D t = ∅ := Finset.filter_eq_empty_iff.mpr fun T hT hcard => by
      have := hD.left T hT; omega
    simp only [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl]

private lemma card_sizeLayer_pairUnion_step {U : Type*} [DecidableEq U]
    {ℓ W : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {A D : Finset (Finset U)} (hA_width : ∀ T ∈ A, T.card ≤ W)
    (B : ℕ → ℕ) (hA_card : ∀ u ≤ W, ((sizeLayer A u).card : ℝ) ≤ (B u : ℝ) * r ^ u)
    (hD : IsUnspread r ℓ D) (t : ℕ) :
    ((sizeLayer (pairUnionFamily A D) t).card : ℝ) ≤
      ((∑ u ∈ Finset.Icc (t - ℓ) (min t W), B u * 2 ^ u : ℕ) : ℝ) * r ^ t := by
  let P := (A ×ˢ D).filter (fun p => (p.fst ∪ p.snd).card = t)
  have hsub_img : sizeLayer (pairUnionFamily A D) t ⊆ P.image (fun p => p.fst ∪ p.snd) :=
    fun T hT => by
      obtain ⟨hTu, hTcard⟩ := mem_sizeLayer.mp hT
      obtain ⟨T₁, h1, T₂, h2, rfl⟩ := mem_pairUnionFamily.mp hTu
      exact Finset.mem_image.mpr
        ⟨(T₁, T₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hTcard⟩, rfl⟩
  let F := fun u (K : Finset U) => D.filter (fun T₂ => T₂.card = t - u + K.card ∧ K ⊆ T₂)
  have hP_sub : P ⊆ (Finset.Icc (t - ℓ) (min t W)).biUnion (fun u =>
      (sizeLayer A u).biUnion (fun T₁ =>
        T₁.powerset.biUnion (fun K => (F u K).image (fun T₂ => (T₁, T₂))))) := by
    rintro ⟨T₁, T₂⟩ hp
    obtain ⟨hp_prod, hcard_union⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
    have hu_le_W : T₁.card ≤ W := hA_width T₁ hp1
    have h2_le_l : T₂.card ≤ ℓ := hD.left T₂ hp2
    have hu_le_t : T₁.card ≤ t := by finset_card
    have ht_sub_le_u : t - ℓ ≤ T₁.card := by finset_card
    exact Finset.mem_biUnion.mpr ⟨T₁.card, Finset.mem_Icc.mpr ⟨ht_sub_le_u, le_min hu_le_t hu_le_W⟩,
      Finset.mem_biUnion.mpr ⟨T₁, mem_sizeLayer.mpr ⟨hp1, rfl⟩,
        Finset.mem_biUnion.mpr ⟨T₁ ∩ T₂, Finset.mem_powerset.mpr Finset.inter_subset_left,
          Finset.mem_image.mpr
            ⟨T₂, Finset.mem_filter.mpr ⟨hp2, by finset_card, Finset.inter_subset_right⟩, rfl⟩⟩⟩⟩
  have hnat : (sizeLayer (pairUnionFamily A D) t).card ≤
      ∑ u ∈ Finset.Icc (t - ℓ) (min t W),
        ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset, (F u K).card :=
    ((Finset.card_le_card hsub_img).trans Finset.card_image_le).trans <|
      (Finset.card_le_card hP_sub).trans <|
        Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ =>
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ =>
            Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hreal : ((sizeLayer (pairUnionFamily A D) t).card : ℝ) ≤
      ∑ u ∈ Finset.Icc (t - ℓ) (min t W),
        ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset, ((F u K).card : ℝ) := by
    exact_mod_cast hnat
  refine hreal.trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu_le_min : u ≤ min t W := (Finset.mem_Icc.mp hu).right
  have hu_le_t : u ≤ t := hu_le_min.trans (min_le_left t W)
  have hu_le_W : u ≤ W := hu_le_min.trans (min_le_right t W)
  have hinner : ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset, ((F u K).card : ℝ) ≤
      ((sizeLayer A u).card : ℝ) * (((2 ^ u : ℕ) : ℝ) * r ^ (t - u)) :=
    calc ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset, ((F u K).card : ℝ)
        ≤ ∑ T₁ ∈ sizeLayer A u, ∑ _K ∈ T₁.powerset, r ^ (t - u) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun K _ => by
            simpa [Nat.add_sub_cancel] using unspread_filter_card_le hr hD K (t - u + K.card)
      _ = ∑ T₁ ∈ sizeLayer A u, ((2 ^ u : ℕ) : ℝ) * r ^ (t - u) :=
          Finset.sum_congr rfl fun T₁ hT₁ => by
            rw [Finset.sum_const, Finset.card_powerset, (mem_sizeLayer.mp hT₁).2, nsmul_eq_mul]
      _ = ((sizeLayer A u).card : ℝ) * (((2 ^ u : ℕ) : ℝ) * r ^ (t - u)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine hinner.trans ?_
  calc ((sizeLayer A u).card : ℝ) * (((2 ^ u : ℕ) : ℝ) * r ^ (t - u))
      ≤ ((B u : ℝ) * r ^ u) * (((2 ^ u : ℕ) : ℝ) * r ^ (t - u)) :=
        mul_le_mul_of_nonneg_right (hA_card u hu_le_W)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _))
    _ = ((B u * 2 ^ u : ℕ) : ℝ) * (r ^ u * r ^ (t - u)) := by push_cast; ring
    _ = ((B u * 2 ^ u : ℕ) : ℝ) * r ^ t := by rw [← pow_add, Nat.add_sub_of_le hu_le_t]

private lemma kUnionFamily_one {U : Type*} [DecidableEq U] (D : Fin 1 → Finset (Finset U)) :
    kUnionFamily 1 D = D 0 := by
  ext T
  simp only [mem_kUnionFamily]
  constructor
  · rintro ⟨ts, hts, rfl⟩
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.singleton_biUnion] using hts 0
  · intro hT
    exact ⟨fun _ => T, fun i => by fin_cases i; exact hT, by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.singleton_biUnion]⟩

private lemma kUnionFamily_succ {U : Type*} [DecidableEq U] {k : ℕ}
    (D : Fin (k + 1) → Finset (Finset U)) :
    kUnionFamily (k + 1) D =
      pairUnionFamily (kUnionFamily k (fun i => D i.castSucc)) (D (Fin.last k)) := by
  ext T
  simp only [mem_kUnionFamily, mem_pairUnionFamily]
  constructor
  · rintro ⟨ts, hts, rfl⟩
    refine ⟨Finset.univ.biUnion (fun i : Fin k => ts i.castSucc),
      ⟨fun i => ts i.castSucc, fun i => hts i.castSucc, rfl⟩, ts (Fin.last k), hts (Fin.last k), ?_⟩
    ext a
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Fin.exists_fin_succ']
  · rintro ⟨_, ⟨ts, hts, rfl⟩, T₂, hT₂, rfl⟩
    refine ⟨Fin.snoc ts T₂, Fin.lastCases (by simpa using hT₂) (fun j => by simpa using hts j), ?_⟩
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]

private lemma pairUnionFamily_eq_kUnionFamily_two {U : Type*} [DecidableEq U]
    (D₁ D₂ : Finset (Finset U)) :
    pairUnionFamily D₁ D₂ = kUnionFamily 2 ![D₁, D₂] := by
  rw [kUnionFamily_succ, kUnionFamily_one]
  rfl

/-- Every set in `kUnionFamily k D` has cardinality at most `k * ℓ` when each `D i` has width
at most `ℓ`. -/
theorem kUnionFamily_width {U : Type*} [DecidableEq U] {k ℓ : ℕ}
    (D : Fin k → Finset (Finset U)) (hD : ∀ i, ∀ T ∈ D i, T.card ≤ ℓ) :
    ∀ T ∈ kUnionFamily k D, T.card ≤ k * ℓ := fun T hT => by
  obtain ⟨ts, hts, rfl⟩ := mem_kUnionFamily.mp hT
  calc (Finset.univ.biUnion ts).card
      ≤ ∑ i : Fin k, (ts i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, ℓ := Finset.sum_le_sum fun i _ => hD i (ts i) (hts i)
    _ = k * ℓ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma card_sizeLayer_kUnionFamily_le {U : Type*} [DecidableEq U]
    {k ℓ : ℕ} {r : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r)
    (D : Fin k → Finset (Finset U)) (hD : ∀ i, IsUnspread r ℓ (D i)) (t : ℕ) :
    ((sizeLayer (kUnionFamily k D) t).card : ℝ) ≤ (interBoundA ℓ k t : ℝ) * r ^ t := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [kUnionFamily_one]
      exact card_sizeLayer_unspread hr (hD 0) t
    | succ m =>
      rw [kUnionFamily_succ]
      exact card_sizeLayer_pairUnion_step hr
        (kUnionFamily_width _ fun i => (hD i.castSucc).left)
        (interBoundA ℓ (m + 1))
        (fun u _ => ih (Nat.succ_pos m) (fun i => D i.castSucc) (fun i => hD i.castSucc) u)
        (hD (Fin.last (m + 1))) t

/-! ### Bounds on the recursive coefficients `interBoundA` and geometric sums -/

private lemma interBoundA_succ_eq (ℓ k t : ℕ) (hk : 1 ≤ k) :
    interBoundA ℓ (k + 1) t =
      ∑ u ∈ Finset.Icc (t - ℓ) (min t (k * ℓ)), interBoundA ℓ k u * 2 ^ u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

private lemma sum_two_pow_Icc_zero (m : ℕ) :
    ∑ u ∈ Finset.Icc 0 m, 2 ^ u = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih, pow_succ]
    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    omega

private lemma interBoundA_two_le (ℓ t : ℕ) (ht : t ≤ ℓ) :
    interBoundA ℓ 2 t = 2 ^ (t + 1) - 1 := by
  rw [interBoundA_succ_eq ℓ 1 t le_rfl, Nat.sub_eq_zero_of_le ht, one_mul, min_eq_left ht]
  have hcongr : ∑ u ∈ Finset.Icc 0 t, interBoundA ℓ 1 u * 2 ^ u = ∑ u ∈ Finset.Icc 0 t, 2 ^ u :=
    Finset.sum_congr rfl fun u hu => by
      have hu_le : u ≤ ℓ := (Finset.mem_Icc.mp hu).2.trans ht
      simp only [interBoundA_one, hu_le, ↓reduceIte, one_mul]
  rw [hcongr, sum_two_pow_Icc_zero]

private lemma interBoundA_two_lt (ℓ t : ℕ) :
    interBoundA ℓ 2 t < 2 ^ (ℓ + 1) := by
  rw [interBoundA_succ_eq ℓ 1 t le_rfl, one_mul]
  have hsub : Finset.Icc (t - ℓ) (min t ℓ) ⊆ Finset.Icc 0 ℓ :=
    Finset.Icc_subset_Icc (Nat.zero_le _) (min_le_right t ℓ)
  calc ∑ u ∈ Finset.Icc (t - ℓ) (min t ℓ), interBoundA ℓ 1 u * 2 ^ u
      ≤ ∑ u ∈ Finset.Icc 0 ℓ, interBoundA ℓ 1 u * 2 ^ u := Finset.sum_le_sum_of_subset hsub
    _ = ∑ u ∈ Finset.Icc 0 ℓ, 2 ^ u := Finset.sum_congr rfl fun u hu => by
        simp only [interBoundA_one, (Finset.mem_Icc.mp hu).2, ↓reduceIte, one_mul]
    _ = 2 ^ (ℓ + 1) - 1 := sum_two_pow_Icc_zero ℓ
    _ < 2 ^ (ℓ + 1) := Nat.sub_lt (Nat.pow_pos (by norm_num)) (by norm_num)

private lemma interBoundA_lt_all (ℓ k t : ℕ) (hk : 2 ≤ k) :
    interBoundA ℓ k t < 2 ^ (k * (k - 1) / 2 * ℓ + k - 1) := by
  induction k, hk using Nat.le_induction generalizing t with
  | base => simpa using interBoundA_two_lt ℓ t
  | succ k hk ih =>
    rw [interBoundA_succ_eq ℓ k t (by omega)]
    have hstep : ∑ u ∈ Finset.Icc (t - ℓ) (min t (k * ℓ)), interBoundA ℓ k u * 2 ^ u <
        2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * 2 ^ (k * ℓ + 1) := by
      calc ∑ u ∈ Finset.Icc (t - ℓ) (min t (k * ℓ)), interBoundA ℓ k u * 2 ^ u
          ≤ ∑ u ∈ Finset.Icc 0 (k * ℓ), interBoundA ℓ k u * 2 ^ u :=
            Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (Nat.zero_le _) (min_le_right _ _))
        _ < ∑ u ∈ Finset.Icc 0 (k * ℓ), 2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * 2 ^ u :=
            Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
              fun u _ => Nat.mul_lt_mul_of_pos_right (ih u) (Nat.pow_pos (by norm_num))
        _ = 2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * (2 ^ (k * ℓ + 1) - 1) := by
            rw [← Finset.mul_sum, sum_two_pow_Icc_zero]
        _ ≤ 2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * 2 ^ (k * ℓ + 1) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    refine hstep.trans_eq ?_
    rw [← pow_add]
    congr 1
    have htri : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
      have h3 : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => omega
        | succ a => simp only [Nat.add_sub_cancel]; ring
      rw [h3, Nat.add_mul_div_left _ _ (by norm_num)]
    have hmul : (k + 1) * k / 2 * ℓ = k * (k - 1) / 2 * ℓ + k * ℓ := by rw [← htri, Nat.add_mul]
    simp only [Nat.add_sub_cancel]
    omega

private lemma geom_two_pow_bound (k t : ℕ) (hk : 1 ≤ k) :
    2 ^ (k - 1) * (∑ u ∈ Finset.Icc 0 t, (2 ^ k) ^ u) ≤ 2 ^ (k * t + k) := by
  induction t with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_zero, mul_one, mul_zero, zero_add]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1)
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _), mul_add, ← pow_mul, mul_add, mul_one]
    have h3 : 2 ^ (k - 1) + 1 ≤ 2 ^ k := by
      have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      omega
    calc 2 ^ (k - 1) * ∑ u ∈ Finset.Icc 0 t, (2 ^ k) ^ u + 2 ^ (k - 1) * 2 ^ (k * t + k)
        ≤ 2 ^ (k * t + k) + 2 ^ (k - 1) * 2 ^ (k * t + k) := Nat.add_le_add_right ih _
      _ = (2 ^ (k - 1) + 1) * 2 ^ (k * t + k) := by ring
      _ ≤ 2 ^ k * 2 ^ (k * t + k) := Nat.mul_le_mul_right _ h3
      _ = 2 ^ (k * (t + 1) + k) := by rw [← pow_add]; congr 1; ring

private lemma interBoundA_lt_small (ℓ k t : ℕ) (hk : 2 ≤ k) (ht : t ≤ ℓ) :
    interBoundA ℓ k t < 2 ^ ((k - 1) * t + k - 1) := by
  induction k, hk using Nat.le_induction generalizing t with
  | base =>
    rw [interBoundA_two_le ℓ t ht, show (2 - 1) * t + 2 - 1 = t + 1 by omega]
    exact Nat.sub_lt (Nat.pow_pos (by norm_num)) (by norm_num)
  | succ k hk ih =>
    rw [interBoundA_succ_eq ℓ k t (by omega), Nat.sub_eq_zero_of_le ht,
      min_eq_left (ht.trans (Nat.le_mul_of_pos_left ℓ (by omega)))]
    have hlt : ∑ u ∈ Finset.Icc 0 t, interBoundA ℓ k u * 2 ^ u <
        ∑ u ∈ Finset.Icc 0 t, 2 ^ ((k - 1) * u + k - 1) * 2 ^ u :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩ fun u hu =>
        Nat.mul_lt_mul_of_pos_right (ih u ((Finset.mem_Icc.mp hu).2.trans ht))
          (Nat.pow_pos (by norm_num))
    have hsum_eq : ∑ u ∈ Finset.Icc 0 t, 2 ^ ((k - 1) * u + k - 1) * 2 ^ u =
        2 ^ (k - 1) * ∑ u ∈ Finset.Icc 0 t, (2 ^ k) ^ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← pow_add, ← pow_mul, ← pow_add]
      congr 1
      have hku : (k - 1) * u + u = k * u := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    refine hlt.trans_le ?_
    rw [hsum_eq, show (k + 1 - 1) * t + (k + 1) - 1 = k * t + k by
      simp only [Nat.add_sub_cancel]; omega]
    exact geom_two_pow_bound k t (by omega)

private lemma familyPotential_filter_eq_sum_layers {U : Type*}
    (F : Finset (Finset U)) (ℓ : ℕ) :
    familyPotential (F.filter (fun T => T.card ≤ ℓ)) =
      ∑ t ∈ Finset.Icc 1 ℓ, t * (sizeLayer F t).card := by
  unfold familyPotential
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 0 ℓ)
    fun T hT => Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hT).2⟩]
  rw [show Finset.Icc 0 ℓ = insert 0 (Finset.Icc 1 ℓ) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).2, zero_add]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hfilt : (F.filter (fun T => T.card ≤ ℓ)).filter (fun T => T.card = t) = sizeLayer F t := by
    ext T
    have ht_le : t ≤ ℓ := (Finset.mem_Icc.mp ht).2
    simp only [Finset.mem_filter, mem_sizeLayer]
    grind
  rw [hfilt, Finset.sum_congr rfl fun x hx => (mem_sizeLayer.mp hx).2,
    Finset.sum_const, smul_eq_mul, mul_comm]

private lemma geom_sum_Icc_one_le {q : ℝ} (hq : 4 ≤ q) (ℓ : ℕ) :
    ∑ t ∈ Finset.Icc 1 ℓ, q ^ t ≤ (4 / 3 : ℝ) * q ^ ℓ := by
  induction ℓ with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, pow_zero, mul_one]
    norm_num
  | succ ℓ ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos ℓ), pow_succ]
    have hq_nn : 0 ≤ q ^ ℓ := pow_nonneg (by linarith) ℓ
    nlinarith

/-! ### Fan-in-2 and fan-in-`k` intersection-counting and potential bounds -/

/-- **Fan-In-2 Intersection-Counting and Potential Bounds.**
For `r ≥ 2`, any `ℓ : ℕ`, and `r`-unspread families `D₁, D₂` of width `≤ ℓ`:
`|U_2^{(t)}| ≤ (2^{t+1} - 1) r^t < 2 (2r)^t` for all `t ≤ ℓ`,
`Φ(U_2^{(≤ ℓ)}) ≤ (8/3) ℓ (2r)^ℓ`, and `|U_2^{(t)}| < 2^{ℓ+1} r^t` for all `t : ℕ`. -/
theorem lemma3_fanin2_intersection {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 2 ≤ r)
    {D₁ D₂ : Finset (Finset U)} (h₁ : IsUnspread r ℓ D₁) (h₂ : IsUnspread r ℓ D₂) :
    (∀ t ≤ ℓ,
      ((sizeLayer (pairUnionFamily D₁ D₂) t).card : ℝ) ≤
        ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * r ^ t ∧
      ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * r ^ t < 2 * (2 * r) ^ t) ∧
    (familyPotential ((pairUnionFamily D₁ D₂).filter (fun T => T.card ≤ ℓ)) : ℝ) ≤
      (8 / 3 : ℝ) * (ℓ : ℝ) * (2 * r) ^ ℓ ∧
    (∀ t : ℕ,
      ((sizeLayer (pairUnionFamily D₁ D₂) t).card : ℝ) < (2 ^ (ℓ + 1) : ℝ) * r ^ t) := by
  have hrpos : 0 < r := by linarith
  have hlayer : ∀ t, ((sizeLayer (pairUnionFamily D₁ D₂) t).card : ℝ) ≤
      (interBoundA ℓ 2 t : ℝ) * r ^ t := fun t => by
    rw [pairUnionFamily_eq_kUnionFamily_two]
    exact card_sizeLayer_kUnionFamily_le (by norm_num) hrpos.le ![D₁, D₂]
      (fun i => by fin_cases i <;> assumption) t
  have hpart1 : ∀ t ≤ ℓ,
      ((sizeLayer (pairUnionFamily D₁ D₂) t).card : ℝ) ≤
        ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * r ^ t ∧
      ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * r ^ t < 2 * (2 * r) ^ t := fun t ht => by
    refine ⟨interBoundA_two_le ℓ t ht ▸ hlayer t, ?_⟩
    have hreal : ((2 ^ (t + 1) - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (t + 1) := by
      exact_mod_cast Nat.sub_lt (Nat.pow_pos (by norm_num)) (by norm_num)
    exact (mul_lt_mul_of_pos_right hreal (pow_pos hrpos t)).trans_eq
      (by rw [pow_succ, mul_pow]; ring)
  refine ⟨hpart1, ?_, fun t => (hlayer t).trans_lt (mul_lt_mul_of_pos_right
    (by exact_mod_cast interBoundA_two_lt ℓ t) (pow_pos hrpos t))⟩
  rw [familyPotential_filter_eq_sum_layers, Nat.cast_sum]
  calc ∑ t ∈ Finset.Icc 1 ℓ, ((t * (sizeLayer (pairUnionFamily D₁ D₂) t).card : ℕ) : ℝ)
      ≤ ∑ t ∈ Finset.Icc 1 ℓ, (ℓ : ℝ) * (2 * (2 * r) ^ t) := Finset.sum_le_sum fun t ht => by
        have htl : t ≤ ℓ := (Finset.mem_Icc.mp ht).2
        rw [Nat.cast_mul]
        exact mul_le_mul (by exact_mod_cast htl) ((hpart1 t htl).1.trans_lt (hpart1 t htl).2).le
          (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (ℓ : ℝ) * ∑ t ∈ Finset.Icc 1 ℓ, (2 * r) ^ t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * (ℓ : ℝ) * ((4 / 3 : ℝ) * (2 * r) ^ ℓ) :=
        mul_le_mul_of_nonneg_left (geom_sum_Icc_one_le (q := 2 * r) (by linarith) ℓ) (by positivity)
    _ = (8 / 3 : ℝ) * (ℓ : ℝ) * (2 * r) ^ ℓ := by ring

/-- **General Fan-In-`k` Intersection-Counting and Potential Bounds.**
For `k ≥ 2`, `r ≥ 2`, `ℓ ≥ 1`, and `r`-unspread families `D_1, ..., D_k` of width `≤ ℓ`:
`|U_k^{(t)}| ≤ A_k(ℓ, t) r^t` with `A_k(ℓ, t) < 2^{k(k-1)/2 · ℓ + k - 1}` for all `t : ℕ`,
`A_k(ℓ, t) < 2^{(k-1)t + k - 1}` and `|U_k^{(t)}| < 2^{k-1} (2^{k-1} r)^t` for all `t ≤ ℓ`,
and `Φ(U_k^{(≤ ℓ)}) < 2^k ℓ (2^{k-1} r)^ℓ`. -/
theorem lemma3_fanink_intersection {U : Type*} [DecidableEq U]
    {k ℓ : ℕ} {r : ℝ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) (hr : 2 ≤ r)
    (D : Fin k → Finset (Finset U)) (hD : ∀ i, IsUnspread r ℓ (D i)) :
    (∀ t : ℕ,
      ((sizeLayer (kUnionFamily k D) t).card : ℝ) ≤ (interBoundA ℓ k t : ℝ) * r ^ t ∧
      interBoundA ℓ k t < 2 ^ (k * (k - 1) / 2 * ℓ + k - 1)) ∧
    (∀ t ≤ ℓ,
      interBoundA ℓ k t < 2 ^ ((k - 1) * t + k - 1) ∧
      ((sizeLayer (kUnionFamily k D) t).card : ℝ) <
        (2 ^ (k - 1) : ℝ) * ((2 ^ (k - 1) : ℝ) * r) ^ t) ∧
    (familyPotential ((kUnionFamily k D).filter (fun T => T.card ≤ ℓ)) : ℝ) <
      (2 ^ k : ℝ) * (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * r) ^ ℓ := by
  have hrpos : 0 < r := by linarith
  have hlayer : ∀ t, ((sizeLayer (kUnionFamily k D) t).card : ℝ) ≤
      (interBoundA ℓ k t : ℝ) * r ^ t := card_sizeLayer_kUnionFamily_le (by omega) hrpos.le D hD
  have hpart2 : ∀ t ≤ ℓ,
      interBoundA ℓ k t < 2 ^ ((k - 1) * t + k - 1) ∧
      ((sizeLayer (kUnionFamily k D) t).card : ℝ) <
        (2 ^ (k - 1) : ℝ) * ((2 ^ (k - 1) : ℝ) * r) ^ t := fun t ht => by
    have hlt_nat := interBoundA_lt_small ℓ k t hk ht
    have hlt_real : (interBoundA ℓ k t : ℝ) < (2 : ℝ) ^ ((k - 1) * t + k - 1) := by
      exact_mod_cast hlt_nat
    refine ⟨hlt_nat, ((hlayer t).trans_lt
      (mul_lt_mul_of_pos_right hlt_real (pow_pos hrpos t))).trans_eq ?_⟩
    rw [show (k - 1) * t + k - 1 = (k - 1) + (k - 1) * t by omega, pow_add, pow_mul, mul_pow]
    ring
  refine ⟨fun t => ⟨hlayer t, interBoundA_lt_all ℓ k t hk⟩, hpart2, ?_⟩
  rw [familyPotential_filter_eq_sum_layers, Nat.cast_sum]
  set q : ℝ := (2 ^ (k - 1) : ℝ) * r
  have h2k1 : (2 : ℝ) ≤ (2 ^ (k - 1) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ k - 1)
  have hq4 : 4 ≤ q := by nlinarith
  have hsum_lt : ∑ t ∈ Finset.Icc 1 ℓ, ((t * (sizeLayer (kUnionFamily k D) t).card : ℕ) : ℝ) <
      ∑ t ∈ Finset.Icc 1 ℓ, (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * q ^ t) :=
    Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩⟩ fun t ht => by
      obtain ⟨ht1, htl⟩ := Finset.mem_Icc.mp ht
      rw [Nat.cast_mul]
      exact (mul_lt_mul_of_pos_left (hpart2 t htl).2
        (by exact_mod_cast (by omega : 0 < t))).trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast htl) (by positivity))
  refine hsum_lt.trans_le ?_
  have h2k : (2 : ℝ) * (2 ^ (k - 1) : ℝ) = (2 ^ k : ℝ) := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  calc ∑ t ∈ Finset.Icc 1 ℓ, (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * q ^ t)
      = (2 ^ (k - 1) : ℝ) * (ℓ : ℝ) * ∑ t ∈ Finset.Icc 1 ℓ, q ^ t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (2 ^ (k - 1) : ℝ) * (ℓ : ℝ) * ((4 / 3 : ℝ) * q ^ ℓ) :=
        mul_le_mul_of_nonneg_left (geom_sum_Icc_one_le hq4 ℓ) (by positivity)
    _ ≤ (2 ^ (k - 1) : ℝ) * (ℓ : ℝ) * (2 * q ^ ℓ) :=
        mul_le_mul_of_nonneg_left (by
          have : 0 ≤ q ^ ℓ := pow_nonneg (by linarith) ℓ
          linarith) (by positivity)
    _ = (2 ^ k : ℝ) * (ℓ : ℝ) * q ^ ℓ := by rw [← h2k]; ring

end Cslib.Circuits.Monotone.RealWPluck

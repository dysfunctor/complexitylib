/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazInterpolation
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.GateAndIntersection
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.SpreadLemma
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.TriangleDAG
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluck
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gate-by-Gate `WPluck` Approximation for Harnik–Raz Polynomial Graphs

Builds wire-level and prefix-level weighted-max spread-plucking (`WPluck`) approximators for
fan-in-`k` monotone real circuits on the padded Harnik–Raz [HarnikRaz2000] polynomial-graph inputs,
combining `lemma1_kary_gate_identity`, `lemma3_fanink_intersection`, `lemma2_wpluck`,
`lemma0_spread_eps`, and `hrPolyProb_subset_hrGraph` [AlweissLovettWuZhang2021],
[CavalarKumarRossman2022], [Pudlak1997], [Razborov1985]. Assembling `circuit_pref_approx` with
YES/NO separation into the final superpolynomial lower bound is tracked in issue #12099.

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.approxWire`: lifts a prefix of gate approximators to any
  circuit wire (constant, active/dummy input coordinate, or earlier gate).

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.approxWire_unspread`,
  `Cslib.Circuits.Monotone.RealWPluck.approxWire_valid`,
  `Cslib.Circuits.Monotone.RealWPluck.approxWire_eval_const`,
  `Cslib.Circuits.Monotone.RealWPluck.approxWire_eval_input`,
  `Cslib.Circuits.Monotone.RealWPluck.approxWire_eval_gate`,
  `Cslib.Circuits.Monotone.RealWPluck.approxWire_rel_evalWire`: structural invariants and
  pointwise evaluation laws for `approxWire`.
* `Cslib.Circuits.Monotone.RealWPluck.circuit_pref_approx`: inductive prefix approximation for
  every fan-in-`k` monotone real circuit with per-gate YES and NO error at most `(1/2) · 4^{-ℓ}`.

## References

* [R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds for the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open Cslib.Combinatorics.BernoulliSubset
open scoped BigOperators

/-! ### Constant, Variable, and Wire Approximators -/

private def constFamily {U : Type*} [DecidableEq U] (c : ℝ) : WeightedFamily U where
  dom := {∅}
  empty_mem := Finset.mem_singleton_self ∅
  weight := fun _ => c

private theorem constFamily_eval {U : Type*} [DecidableEq U] (c : ℝ) (x : Finset U) :
    (constFamily c).eval x = c :=
  le_antisymm (WeightedFamily.eval_le_iff.mpr fun _ _ _ => le_rfl)
    ((constFamily c).le_eval (Finset.mem_singleton_self ∅) (Finset.empty_subset x))

private theorem constFamily_unspread {U : Type*} [DecidableEq U] (c : ℝ) {ℓ : ℕ} {r : ℝ}
    (hr : 0 < r) : IsUnspread r ℓ (constFamily (U := U) c).dom := by
  refine ⟨fun T hT => ?_, fun K s hKs _ => ?_⟩
  · simp only [constFamily, Finset.mem_singleton] at hT
    subst hT
    exact Nat.zero_le ℓ
  have hempty : (constFamily (U := U) c).dom.filter (fun T => T.card = s ∧ K ⊆ T) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun T hT h => by
      simp only [constFamily, Finset.mem_singleton] at hT
      subst hT
      have := h.1
      simp only [Finset.card_empty] at this
      omega
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  positivity

private theorem constFamily_valid {m q : ℕ} (c : ℝ) :
    ∀ T ∈ (constFamily (U := Fin m × Fin q) c).dom, IsValid T := fun T hT => by
  simp only [constFamily, Finset.mem_singleton] at hT
  subst hT
  exact isValid_empty

private def varFamily {U : Type*} [DecidableEq U] (e : U) : WeightedFamily U where
  dom := {∅, {e}}
  empty_mem := Finset.mem_insert_self ∅ _
  weight := fun T => if T = ∅ then 0 else 1

private theorem varFamily_eval {U : Type*} [DecidableEq U] (e : U) (x : Finset U) :
    (varFamily e).eval x = if e ∈ x then 1 else 0 := by
  refine le_antisymm (WeightedFamily.eval_le_iff.mpr fun T hTm hTx => ?_) ?_
  · simp only [varFamily, Finset.mem_insert, Finset.mem_singleton] at hTm ⊢
    rcases hTm with rfl | rfl
    · simp only [↓reduceIte]; split_ifs <;> norm_num
    · have he : e ∈ x := Finset.singleton_subset_iff.mp hTx
      simp only [he, (Finset.singleton_nonempty e).ne_empty, ↓reduceIte, le_rfl]
  · split_ifs with he
    · simpa only [varFamily, (Finset.singleton_nonempty e).ne_empty, ↓reduceIte] using
        (varFamily e).le_eval (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (Finset.singleton_subset_iff.mpr he)
    · simpa only [varFamily, ↓reduceIte] using
        (varFamily e).le_eval (Finset.mem_insert_self _ _) (Finset.empty_subset x)

private theorem varFamily_unspread {U : Type*} [DecidableEq U] (e : U) {ℓ : ℕ} {r : ℝ}
    (hℓ : 1 ≤ ℓ) (hr : 1 < r) : IsUnspread r ℓ (varFamily e).dom := by
  refine ⟨fun T hT => ?_, fun K s hKs _ => ?_⟩
  · simp only [varFamily, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact Nat.zero_le ℓ
    · simpa only [Finset.card_singleton] using hℓ
  · have hsub : (varFamily e).dom.filter (fun T => T.card = s ∧ K ⊆ T) ⊆ {({e} : Finset U)} :=
      fun T hT => by
        simp only [Finset.mem_filter, varFamily, Finset.mem_insert, Finset.mem_singleton] at hT ⊢
        rcases hT.1 with rfl | rfl
        · have := hT.2.1; simp only [Finset.card_empty] at this; omega
        · rfl
    have hcard_le : ((varFamily e).dom.filter (fun T => T.card = s ∧ K ⊆ T)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    exact lt_of_le_of_lt (by exact_mod_cast hcard_le) (one_lt_pow₀ hr (by omega))

private theorem varFamily_valid {m q : ℕ} (e : Fin m × Fin q) :
    ∀ T ∈ (varFamily e).dom, IsValid T := fun T hT => by
  simp only [varFamily, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl <;> simp

/-- Lift a prefix of gate approximators `F` to any wire `w : Wire N g`, mapping dummy coordinates
`idx ≥ hrN k ℓ` to constant `0`. -/
def approxWire {k ℓ N g : ℕ}
    (F : Fin g → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))) :
    Wire N g → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))
  | Wire.const c => constFamily c
  | Wire.input idx =>
    if hidx : idx.val < hrN k ℓ then
      varFamily
        (⟨idx.val / hrQ k ℓ,
            Nat.div_lt_of_lt_mul (by rw [hrN, mul_comm] at hidx; exact hidx)⟩,
         ⟨idx.val % hrQ k ℓ, Nat.mod_lt _ (hrQ_pos k ℓ)⟩)
    else
      constFamily 0
  | Wire.gate prev => F prev

/-- `approxWire` preserves `r`-unspreadness whenever `1 ≤ ℓ` and `1 < r`. -/
theorem approxWire_unspread {k ℓ N g : ℕ} {r : ℝ} (hℓ : 1 ≤ ℓ) (hr : 1 < r)
    {F : Fin g → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))}
    (hF : ∀ i, IsUnspread r ℓ (F i).dom) (w : Wire N g) :
    IsUnspread r ℓ (approxWire F w).dom := by
  cases w with
  | const c => exact constFamily_unspread c (by linarith)
  | input idx =>
    simp only [approxWire]
    split_ifs
    · exact varFamily_unspread _ hℓ hr
    · exact constFamily_unspread 0 (by linarith)
  | gate prev => exact hF prev

/-- `approxWire` preserves column-injective validity (`IsValid`). -/
theorem approxWire_valid {k ℓ N g : ℕ}
    {F : Fin g → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))}
    (hF : ∀ i, ∀ T ∈ (F i).dom, IsValid T) (w : Wire N g) :
    ∀ T ∈ (approxWire F w).dom, IsValid T := by
  cases w with
  | const c => exact constFamily_valid c
  | input idx =>
    simp only [approxWire]
    split_ifs
    · exact varFamily_valid _
    · exact constFamily_valid 0
  | gate prev => exact hF prev

/-- Evaluation of `approxWire` on a constant wire `Wire.const c`. -/
@[simp]
theorem approxWire_eval_const {k ℓ N g : ℕ}
    (F : Fin g → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (c : ℝ) (z : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))) :
    (approxWire F (Wire.const c : Wire N g)).eval z = c :=
  constFamily_eval c z

/-- Evaluation of `approxWire` on `Wire.input idx` matches membership in `padToN N z`. -/
@[simp]
theorem approxWire_eval_input {k ℓ N g : ℕ}
    (F : Fin g → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (idx : Fin N) (z : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))) :
    (approxWire F (Wire.input idx)).eval z = if idx ∈ padToN N z then 1 else 0 := by
  by_cases hidx : idx.val < hrN k ℓ
  · have hidx' : idx.val < hrCol k ℓ * hrQ k ℓ := by rw [← hrN]; exact hidx
    simp only [approxWire, hidx, ↓reduceDIte, varFamily_eval,
      mem_padToN_iff_lt (m := hrCol k ℓ) (hrQ_pos k ℓ) z idx hidx']
  · have hge : hrCol k ℓ * hrQ k ℓ ≤ idx.val := by rw [← hrN]; exact Nat.le_of_not_lt hidx
    simp only [approxWire, hidx, ↓reduceDIte, constFamily_eval,
      not_mem_padToN_of_ge z idx hge, ↓reduceIte]

/-- Evaluation of `approxWire` on an internal gate wire `Wire.gate prev`. -/
@[simp]
theorem approxWire_eval_gate {k ℓ N g : ℕ}
    (F : Fin g → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (prev : Fin g) (z : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))) :
    (approxWire F (Wire.gate prev : Wire N g)).eval z = (F prev).eval z := by
  simp only [approxWire]

/-- Lift any reflexive real relation from gate-prefix values to arbitrary circuit wires evaluated
through `approxWire`. -/
theorem approxWire_rel_evalWire {k ℓ N S m : ℕ} {R : ℝ → ℝ → Prop} (hrefl : ∀ r, R r r)
    (C : MonotoneRealCircuit k N S)
    (F : Fin m → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (z : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))) (hm : m ≤ S) (w : Wire N m)
    (hprev : ∀ prev : Fin m, R (C.evalPrefix (padToN N z) m hm prev) ((F prev).eval z)) :
    R (C.evalWire (padToN N z) hm w) ((approxWire F w).eval z) := by
  cases w with
  | const c => simp only [MonotoneRealCircuit.evalWire_const, approxWire_eval_const, hrefl]
  | input idx => simp only [MonotoneRealCircuit.evalWire_input, approxWire_eval_input, hrefl]
  | gate prev => rw [evalWire_gate_eq_evalPrefix, approxWire_eval_gate]; exact hprev prev

/-! ### Per-Gate YES/NO Error Bounds and Inductive Prefix Approximation -/

private noncomputable def truncValidFamily {m q : ℕ} (ℓ : ℕ)
    (F : WeightedFamily (Fin m × Fin q)) : WeightedFamily (Fin m × Fin q) where
  dom := open Classical in F.dom.filter (fun T => IsValid T ∧ T.card ≤ ℓ)
  empty_mem := by
    classical
    exact Finset.mem_filter.mpr ⟨F.empty_mem, isValid_empty, Nat.zero_le ℓ⟩
  weight := F.weight

private theorem mem_truncValidFamily_dom {m q : ℕ} {ℓ : ℕ}
    {F : WeightedFamily (Fin m × Fin q)} {T : Finset (Fin m × Fin q)} :
    T ∈ (truncValidFamily ℓ F).dom ↔ T ∈ F.dom ∧ IsValid T ∧ T.card ≤ ℓ := by
  classical
  simp only [truncValidFamily, Finset.mem_filter]

open Classical in
private theorem hrPolyProb_truncValid_lt_le {k ℓ : ℕ}
    (F_raw : WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (hraw_card_le : ∀ T ∈ F_raw.dom, T.card ≤ k * ℓ) :
    hrPolyProb k ℓ
        (fun P => (truncValidFamily ℓ F_raw).eval (hrGraph k ℓ P) < F_raw.eval (hrGraph k ℓ P)) ≤
      ∑ t ∈ Finset.Icc (ℓ + 1) (k * ℓ),
        ∑ T ∈ (sizeLayer F_raw.dom t).filter IsValid,
          hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) := by
  classical
  have himp : ∀ P, (truncValidFamily ℓ F_raw).eval (hrGraph k ℓ P) < F_raw.eval (hrGraph k ℓ P) →
      ∃ t ∈ Finset.Icc (ℓ + 1) (k * ℓ),
        ∃ T ∈ (sizeLayer F_raw.dom t).filter IsValid, T ⊆ hrGraph k ℓ P := fun P hlt => by
    obtain ⟨T, hTdom, hTsub, hTeq⟩ := F_raw.exists_eq_eval (hrGraph k ℓ P)
    have hTv : IsValid T := isValid_subset hTsub (isValid_hrGraph k ℓ P)
    have hTgt : ℓ < T.card := Nat.lt_of_not_ge fun hle => not_le_of_gt (hTeq ▸ hlt) <|
      (truncValidFamily ℓ F_raw).le_eval (mem_truncValidFamily_dom.mpr ⟨hTdom, hTv, hle⟩) hTsub
    exact ⟨T.card, Finset.mem_Icc.mpr ⟨hTgt, hraw_card_le T hTdom⟩, T,
      Finset.mem_filter.mpr ⟨mem_sizeLayer.mpr ⟨hTdom, rfl⟩, hTv⟩, hTsub⟩
  calc hrPolyProb k ℓ
        (fun P => (truncValidFamily ℓ F_raw).eval (hrGraph k ℓ P) < F_raw.eval (hrGraph k ℓ P))
      ≤ hrPolyProb k ℓ (fun P => ∃ t ∈ Finset.Icc (ℓ + 1) (k * ℓ),
          ∃ T ∈ (sizeLayer F_raw.dom t).filter IsValid, T ⊆ hrGraph k ℓ P) :=
        hrPolyProb_mono k ℓ himp
    _ ≤ ∑ t ∈ Finset.Icc (ℓ + 1) (k * ℓ),
          hrPolyProb k ℓ (fun P => ∃ T ∈ (sizeLayer F_raw.dom t).filter IsValid,
            T ⊆ hrGraph k ℓ P) := hrPolyProb_exists_finset_le k ℓ _ _
    _ ≤ ∑ t ∈ Finset.Icc (ℓ + 1) (k * ℓ),
          ∑ T ∈ (sizeLayer F_raw.dom t).filter IsValid,
            hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) :=
        Finset.sum_le_sum fun _ _ => hrPolyProb_exists_finset_le k ℓ _ _

private theorem sum_Icc_hrR_div_hrQ_le {k ℓ : ℕ} (hk : 2 ≤ k) :
    ∑ t ∈ Finset.Icc (ℓ + 1) (k * ℓ), ((hrR k ℓ : ℝ) / (hrQ k ℓ : ℝ)) ^ t ≤
      ((4 * (2 : ℝ) ^ (k * (k - 1) / 2))⁻¹) ^ (ℓ + 1) * ((8 : ℝ) / 7) := by
  set c := k * (k - 1) / 2
  set x : ℝ := (hrR k ℓ : ℝ) / (hrQ k ℓ : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx8 : x ≤ (1 : ℝ) / 8 := hrR_div_hrQ_le_eighth hk
  have hrq_c : x ≤ (4 * (2 : ℝ) ^ c)⁻¹ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hrQ_pos k ℓ)), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hnat : 4 * (2 : ℝ) ^ c * (hrR k ℓ : ℝ) ≤ (hrQ k ℓ : ℝ) := by
      exact_mod_cast hrQ_ge_four_mul (k := k) (ℓ := ℓ)
    linarith
  rw [← Finset.Ico_succ_right_eq_Icc]
  calc ∑ t ∈ Finset.Ico (ℓ + 1) (k * ℓ + 1), x ^ t
      ≤ x ^ (ℓ + 1) / (1 - x) := geom_sum_Ico_le_of_lt_one hx0 (by linarith)
    _ ≤ ((4 * (2 : ℝ) ^ c)⁻¹) ^ (ℓ + 1) / (7 / 8 : ℝ) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ hx0 hrq_c _) (by norm_num) (by linarith)
    _ = ((4 * (2 : ℝ) ^ c)⁻¹) ^ (ℓ + 1) * ((8 : ℝ) / 7) := by ring

private theorem step_gate_yes_bound {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ)
    (φ : (Fin k → ℝ) → ℝ)
    (F : Fin k → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (hU : ∀ i, IsUnspread (hrR k ℓ : ℝ) ℓ (F i).dom) :
    let F_raw := WeightedFamily.combine k φ F
    let F_trunc := truncValidFamily ℓ F_raw
    hrPolyProb k ℓ (fun P => F_trunc.eval (hrGraph k ℓ P) < F_raw.eval (hrGraph k ℓ P)) ≤
      (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
  classical
  intro F_raw F_trunc
  have hℓ1 : 1 ≤ ℓ := by omega
  have hr2 : (2 : ℝ) ≤ (hrR k ℓ : ℝ) := by exact_mod_cast hrR_ge_two (k := k) hℓ1
  have hmq : hrCol k ℓ ≤ hrQ k ℓ := (hrCol_lt_hrQ hk hℓ).le
  have hraw_card_le : ∀ T ∈ F_raw.dom, T.card ≤ k * ℓ :=
    kUnionFamily_width (fun i => (F i).dom) fun i => (hU i).left
  have hinter := lemma3_fanink_intersection hk hℓ1 hr2 (fun i => (F i).dom) hU
  set c := k * (k - 1) / 2
  have hinner : ∀ t ∈ Finset.Icc (ℓ + 1) (k * ℓ),
      (∑ T ∈ (sizeLayer F_raw.dom t).filter IsValid,
        hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P)) ≤
      (2 : ℝ) ^ (c * ℓ + k - 1) * ((hrR k ℓ : ℝ) / (hrQ k ℓ : ℝ)) ^ t := fun t ht => by
    have ht_le : t ≤ k * ℓ := (Finset.mem_Icc.mp ht).2
    have heach : ∀ T ∈ (sizeLayer F_raw.dom t).filter IsValid,
        hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) = ((hrQ k ℓ : ℝ) ^ t)⁻¹ := fun T hT => by
      obtain ⟨hTl, hTv⟩ := Finset.mem_filter.mp hT
      have hTcard : T.card = t := (mem_sizeLayer.mp hTl).2
      rw [hrPolyProb_subset_hrGraph hmq T hTv (by rw [hrD]; omega), hTcard]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    have hcard_filt : (((sizeLayer F_raw.dom t).filter IsValid).card : ℝ) ≤
        ((sizeLayer F_raw.dom t).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have hlayer := hinter.left t
    have hA_lt : (interBoundA ℓ k t : ℝ) ≤ (2 : ℝ) ^ (c * ℓ + k - 1) := by
      exact_mod_cast hlayer.right.le
    calc (((sizeLayer F_raw.dom t).filter IsValid).card : ℝ) * ((hrQ k ℓ : ℝ) ^ t)⁻¹
        ≤ ((sizeLayer F_raw.dom t).card : ℝ) * ((hrQ k ℓ : ℝ) ^ t)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_filt (by positivity)
      _ ≤ ((interBoundA ℓ k t : ℝ) * (hrR k ℓ : ℝ) ^ t) * ((hrQ k ℓ : ℝ) ^ t)⁻¹ :=
          mul_le_mul_of_nonneg_right hlayer.left (by positivity)
      _ ≤ ((2 : ℝ) ^ (c * ℓ + k - 1) * (hrR k ℓ : ℝ) ^ t) * ((hrQ k ℓ : ℝ) ^ t)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_lt (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (c * ℓ + k - 1) * ((hrR k ℓ : ℝ) / (hrQ k ℓ : ℝ)) ^ t := by
          rw [div_pow, div_eq_mul_inv, mul_assoc]
  have hkc : k - 1 ≤ c :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr
      (by have := Nat.mul_le_mul_right (k - 1) hk; linarith)
  have hpow_le : (2 : ℝ) ^ (c * ℓ + k - 1) ≤ (2 : ℝ) ^ (c * (ℓ + 1)) := by
    have : c * (ℓ + 1) = c * ℓ + c := by ring
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc hrPolyProb k ℓ (fun P => F_trunc.eval (hrGraph k ℓ P) < F_raw.eval (hrGraph k ℓ P))
      ≤ ∑ t ∈ Finset.Icc (ℓ + 1) (k * ℓ),
          (2 : ℝ) ^ (c * ℓ + k - 1) * ((hrR k ℓ : ℝ) / (hrQ k ℓ : ℝ)) ^ t :=
        (hrPolyProb_truncValid_lt_le F_raw hraw_card_le).trans (Finset.sum_le_sum hinner)
    _ = (2 : ℝ) ^ (c * ℓ + k - 1) *
          ∑ t ∈ Finset.Icc (ℓ + 1) (k * ℓ), ((hrR k ℓ : ℝ) / (hrQ k ℓ : ℝ)) ^ t :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ (c * (ℓ + 1)) * (((4 * (2 : ℝ) ^ c)⁻¹) ^ (ℓ + 1) * ((8 : ℝ) / 7)) :=
        mul_le_mul hpow_le (sum_Icc_hrR_div_hrQ_le hk)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (2 / 7 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
        rw [inv_pow, mul_pow, ← pow_mul, pow_succ (4 : ℝ) ℓ]
        field_simp [show (2 : ℝ) ^ (c * (ℓ + 1)) ≠ 0 by positivity,
          show (4 : ℝ) ^ ℓ ≠ 0 by positivity]
        ring
    _ ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private def hrEpsDenom (k ℓ : ℕ) : ℕ := 2 ^ (k + 1) * ℓ * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ

private theorem hrEpsDenom_ratio {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) :
    ((2 ^ k : ℝ) * (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * (hrR k ℓ : ℝ)) ^ ℓ) *
      ((hrEpsDenom k ℓ : ℝ))⁻¹ = (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
  have hr_pos : (0 : ℝ) < (hrR k ℓ : ℝ) := by exact_mod_cast (by grind : 0 < hrR k ℓ)
  have hpow1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
  have hpow2 : (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num; ring
  have hbase_eq : ((2 : ℝ) ^ (k + 1) * (hrR k ℓ : ℝ)) ^ ℓ =
      (4 : ℝ) ^ ℓ * ((2 : ℝ) ^ (k - 1) * (hrR k ℓ : ℝ)) ^ ℓ := by
    rw [hpow2, mul_assoc 4, mul_pow]
  rw [show (hrEpsDenom k ℓ : ℝ) =
      (2 ^ (k + 1) : ℝ) * (ℓ : ℝ) * ((2 ^ (k + 1) : ℝ) * (hrR k ℓ : ℝ)) ^ ℓ by
        rw [hrEpsDenom]; push_cast; rfl,
    hbase_eq, hpow1]
  field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity, show (ℓ : ℝ) ≠ 0 by positivity,
    show ((2 : ℝ) ^ (k - 1) * (hrR k ℓ : ℝ)) ^ ℓ ≠ 0 by positivity,
    show (4 : ℝ) ^ ℓ ≠ 0 by positivity]

private theorem step_gate_no_bound {U : Type*} [Fintype U] [DecidableEq U]
    {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ)
    {F_trunc : WeightedFamily U}
    (tr : WPluckTrace ℓ (hrR k ℓ : ℝ) F_trunc)
    (hsteps_lt : (tr.steps : ℝ) <
      (2 ^ k : ℝ) * (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * (hrR k ℓ : ℝ)) ^ ℓ) :
    (∑ j : Fin tr.steps, ((1 : ℝ) / 4) ^ (tr.core j).card *
      bernProb Finset.univ ((1 : ℝ) / 4) (fun Y => ∀ A ∈ tr.link j, ¬ A ⊆ Y)) ≤
    (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hM_pos : 0 < hrEpsDenom k ℓ := by
    have : 0 < hrR k ℓ := by grind
    rw [hrEpsDenom]; positivity
  have hε0 : (0 : ℝ) < ((hrEpsDenom k ℓ : ℝ))⁻¹ := by positivity
  have hceil : Nat.ceil (1 / ((hrEpsDenom k ℓ : ℝ))⁻¹) = hrEpsDenom k ℓ := by
    rw [one_div, inv_inv, Nat.ceil_natCast]
  have hterm_le : ∀ j : Fin tr.steps,
      ((1 : ℝ) / 4) ^ (tr.core j).card *
        bernProb Finset.univ ((1 : ℝ) / 4) (fun Y => ∀ A ∈ tr.link j, ¬ A ⊆ Y) ≤
        ((hrEpsDenom k ℓ : ℝ))⁻¹ := fun j => by
    have hlog_le :
        Nat.log 2 (Nat.ceil (1 / ((hrEpsDenom k ℓ : ℝ))⁻¹) * tr.linkSize j) ≤
        Nat.log 2 (2 ^ (k + 1) * ℓ ^ 2 * (2 ^ (k + 1) * hrR k ℓ) ^ ℓ) := by
      rw [hceil, hrEpsDenom]
      exact Nat.log_mono_right <|
        (Nat.mul_le_mul_left _ ((tr.linkSize_le j).trans (Nat.sub_le _ _))).trans_eq (by ring)
    have hcond :
        6 * ((Nat.log 2 (Nat.ceil (1 / ((hrEpsDenom k ℓ : ℝ))⁻¹) * tr.linkSize j) + 1 : ℕ) : ℝ) /
            ((1 : ℝ) / 4) ≤ (hrR k ℓ : ℝ) := by
      have hnat := (Nat.mul_le_mul_left 24 (Nat.add_le_add_right hlog_le 1)).trans (hrP1 hk hℓ)
      cast_linarith [hnat]
    have hspread := lemma0_spread_eps (by norm_num) (by norm_num) hε0 (tr.link_spread j) hcond
    have hcompl :
        bernProb Finset.univ ((1 : ℝ) / 4) (fun Y => ∀ A ∈ tr.link j, ¬ A ⊆ Y) =
        1 - bernProb Finset.univ ((1 : ℝ) / 4) (fun Y => ∃ A ∈ tr.link j, A ⊆ Y) :=
      (bernProb_congr fun _ _ => by push Not; rfl).trans (bernProb_compl _ _ _)
    exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (by rw [hcompl]; linarith)
      (bernProb_nonneg Finset.univ (by norm_num) (by norm_num) _) (by norm_num)).trans_eq
      (one_mul _)
  calc (∑ j : Fin tr.steps, ((1 : ℝ) / 4) ^ (tr.core j).card *
          bernProb Finset.univ ((1 : ℝ) / 4) (fun Y => ∀ A ∈ tr.link j, ¬ A ⊆ Y))
      ≤ ∑ _j : Fin tr.steps, ((hrEpsDenom k ℓ : ℝ))⁻¹ := Finset.sum_le_sum fun j _ => hterm_le j
    _ = (tr.steps : ℝ) * ((hrEpsDenom k ℓ : ℝ))⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((2 ^ k : ℝ) * (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * (hrR k ℓ : ℝ)) ^ ℓ) *
          ((hrEpsDenom k ℓ : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hsteps_lt.le hε0.le
    _ = (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := hrEpsDenom_ratio hk hℓ1

private theorem step_gate_approx {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ)
    (φ : (Fin k → ℝ) → ℝ) (hφ : IsMonotoneGate k φ)
    (F : Fin k → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (hU : ∀ i, IsUnspread (hrR k ℓ : ℝ) ℓ (F i).dom) :
    ∃ F_out : WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)),
      IsUnspread (hrR k ℓ : ℝ) ℓ F_out.dom ∧
      (∀ T ∈ F_out.dom, IsValid T) ∧
      hrPolyProb k ℓ (fun P => F_out.eval (hrGraph k ℓ P) <
        φ (fun i => (F i).eval (hrGraph k ℓ P))) ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ ∧
      bernProb Finset.univ ((1 : ℝ) / 4) (fun Y =>
        φ (fun i => (F i).eval Y) < F_out.eval Y) ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
  classical
  have hℓ1 : 1 ≤ ℓ := by omega
  have hr2 : (2 : ℝ) ≤ (hrR k ℓ : ℝ) := by exact_mod_cast hrR_ge_two (k := k) hℓ1
  let U := Fin (hrCol k ℓ) × Fin (hrQ k ℓ)
  let F_raw : WeightedFamily U := WeightedFamily.combine k φ F
  have hraw_eval : ∀ z : Finset U, F_raw.eval z = φ (fun i => (F i).eval z) :=
    lemma1_kary_gate_identity φ hφ F
  let F_trunc : WeightedFamily U := truncValidFamily ℓ F_raw
  have htrunc_le_raw : ∀ z : Finset U, F_trunc.eval z ≤ F_raw.eval z :=
    WeightedFamily.eval_le_of_dom_subset (Finset.filter_subset _ _) fun _ _ => le_rfl
  have hinter := lemma3_fanink_intersection hk hℓ1 hr2 (fun i => (F i).dom) hU
  obtain ⟨tr, htr_mono, htr_prob⟩ := lemma2_wpluck (by linarith : (0 : ℝ) < (hrR k ℓ : ℝ))
    F_trunc fun T hT => (mem_truncValidFamily_dom.mp hT).2.2
  let F_out := tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩
  refine ⟨F_out, tr.out_unspread, fun T hT => ?_, ?_, ?_⟩
  · obtain ⟨T₀, hT₀, hsub⟩ := tr.dom_sub_init ⟨tr.steps, Nat.lt_succ_self _⟩ T hT
    exact isValid_subset hsub (mem_truncValidFamily_dom.mp hT₀).2.1
  · exact (hrPolyProb_mono k ℓ fun P hlt =>
      (htr_mono (hrGraph k ℓ P)).trans_lt (hraw_eval _ ▸ hlt)).trans
        (step_gate_yes_bound hk hℓ φ F hU)
  · have hno1 : bernProb Finset.univ ((1 : ℝ) / 4)
        (fun Y => φ (fun i => (F i).eval Y) < F_out.eval Y) ≤
        bernProb Finset.univ ((1 : ℝ) / 4) (fun Y => F_trunc.eval Y < F_out.eval Y) :=
      bernProb_mono (by norm_num) (by norm_num) fun Y _ hlt =>
        (htrunc_le_raw Y).trans_lt (by rw [hraw_eval]; exact hlt)
    have hpot_sub : familyPotential F_trunc.dom ≤
        familyPotential (F_raw.dom.filter (fun T => T.card ≤ ℓ)) :=
      Finset.sum_le_sum_of_subset fun T hT =>
        let h := mem_truncValidFamily_dom.mp hT
        Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
    have hsteps_lt : (tr.steps : ℝ) <
        (2 ^ k : ℝ) * (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * (hrR k ℓ : ℝ)) ^ ℓ :=
      lt_of_le_of_lt (by exact_mod_cast tr.steps_le.trans hpot_sub) hinter.right.right
    exact (hno1.trans (htr_prob ((1 : ℝ) / 4) (by norm_num) (by norm_num))).trans
      (step_gate_no_bound hk hℓ tr hsteps_lt)

private theorem evalPrefix_succ_rel {k ℓ N S m : ℕ} {R : ℝ → ℝ → Prop}
    (hrefl : ∀ r, R r r) (htrans : ∀ a b c, R a b → R b c → R a c)
    (C : MonotoneRealCircuit k N S) (hm : m + 1 ≤ S)
    (hgate : ∀ a b : Fin k → ℝ, (∀ j, R (a j) (b j)) →
      R (C.gateFn ⟨m, hm⟩ a) (C.gateFn ⟨m, hm⟩ b))
    (F : Fin m → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (F_new : WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (z : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (hprev : ∀ g : Fin m,
      R (C.evalPrefix (padToN N z) m (Nat.le_of_succ_le hm) g) ((F g).eval z))
    (hcur : R (C.gateFn ⟨m, hm⟩ (fun j => (approxWire F (C.gateIn ⟨m, hm⟩ j)).eval z))
      (F_new.eval z))
    (g : Fin (m + 1)) :
    R (C.evalPrefix (padToN N z) (m + 1) hm g)
      ((if hg : g.val < m then F ⟨g.val, hg⟩ else F_new).eval z) := by
  by_cases hg : g.val < m
  · simp only [hg, ↓reduceDIte, C.evalPrefix_succ_lt _ hm g hg]
    exact hprev ⟨g.val, hg⟩
  · simp only [hg, ↓reduceDIte]
    rw [show g = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (show g.val = m by have := g.isLt; omega),
      evalPrefix_succ_last C _ hm]
    exact htrans _ _ _ (hgate _ _ fun j =>
      approxWire_rel_evalWire hrefl C F z (Nat.le_of_succ_le hm) (C.gateIn ⟨m, hm⟩ j) hprev) hcur

/-- Inductive prefix approximation for any fan-in-`k` monotone real circuit `C` on padded Harnik–Raz
inputs: the first `m ≤ S` gates are approximated by valid `r_k`-unspread weighted families with
YES and NO failure events each of probability at most `m · (1/2) · 4^{-ℓ}` (the downstream
YES/NO separation and superpolynomial lower-bound assembly are tracked in issue #12099). -/
theorem circuit_pref_approx {k N S : ℕ} (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N)
    (C : MonotoneRealCircuit k N S) :
    let ℓ := hrEll k N
    ∀ (m : ℕ) (hm : m ≤ S),
      ∃ (F : Fin m → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
        (E_yes : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop)
        (E_no : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) → Prop),
        (∀ g : Fin m, IsUnspread (hrR k ℓ : ℝ) ℓ (F g).dom) ∧
        (∀ g : Fin m, ∀ T ∈ (F g).dom, IsValid T) ∧
        hrPolyProb k ℓ E_yes ≤ (m : ℝ) * ((1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) ∧
        bernProb Finset.univ ((1 : ℝ) / 4) E_no ≤ (m : ℝ) * ((1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) ∧
        (∀ P, ¬ E_yes P → ∀ g : Fin m,
          C.evalPrefix (padToN N (hrGraph k ℓ P)) m hm g ≤ (F g).eval (hrGraph k ℓ P)) ∧
        (∀ Y, ¬ E_no Y → ∀ g : Fin m,
          (F g).eval Y ≤ C.evalPrefix (padToN N Y) m hm g) := by
  intro ℓ m
  have hℓ : max 10 k ≤ ℓ := (hrEll_spec hk hN).left
  have hℓ1 : 1 ≤ ℓ := by omega
  have hr1 : (1 : ℝ) < (hrR k ℓ : ℝ) := by have := hrR_ge_two (k := k) hℓ1; cast_linarith
  induction m with
  | zero =>
    exact fun _ => ⟨Fin.elim0, fun _ => False, fun _ => False,
      fun g => Fin.elim0 g, fun g => Fin.elim0 g, by simp, by simp,
      fun _ _ g => Fin.elim0 g, fun _ _ g => Fin.elim0 g⟩
  | succ m ih =>
    intro hm
    obtain ⟨F, E_yes, E_no, hU, hV, hPyes, hPno, hEvalYes, hEvalNo⟩ := ih (Nat.le_of_succ_le hm)
    let g_cur : Fin S := ⟨m, hm⟩
    let G := fun j => approxWire F (C.gateIn g_cur j)
    obtain ⟨F_new, hU_new, hV_new, hYes_new, hNo_new⟩ :=
      step_gate_approx hk hℓ (C.gateFn g_cur) (C.gateMono g_cur) G
        (fun j => approxWire_unspread hℓ1 hr1 hU (C.gateIn g_cur j))
    let F' : Fin (m + 1) → WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) :=
      fun i => if hi : i.val < m then F ⟨i.val, hi⟩ else F_new
    have hstep_sum : (m : ℝ) * ((1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) + (1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ =
        ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) := by push_cast; ring
    refine ⟨F', fun P => E_yes P ∨ F_new.eval (hrGraph k ℓ P) <
        C.gateFn g_cur (fun j => (G j).eval (hrGraph k ℓ P)),
      fun Y => E_no Y ∨ C.gateFn g_cur (fun j => (G j).eval Y) < F_new.eval Y,
      fun g => by
        dsimp only [F']
        split_ifs with hg
        · exact hU ⟨g.val, hg⟩
        · exact hU_new,
      fun g => by
        dsimp only [F']
        split_ifs with hg
        · exact hV ⟨g.val, hg⟩
        · exact hV_new,
      (hrPolyProb_or_le k ℓ _ _).trans ((add_le_add hPyes hYes_new).trans_eq hstep_sum),
      (bernProb_or_le Finset.univ (by norm_num) (by norm_num) _ _).trans
        ((add_le_add hPno hNo_new).trans_eq hstep_sum),
      fun P hnot g =>
        let ⟨h1, h2⟩ := not_or.mp hnot
        evalPrefix_succ_rel (R := (· ≤ ·)) (fun _ => le_rfl) (fun _ _ _ => le_trans) C hm
          (C.gateMono g_cur) F F_new (hrGraph k ℓ P) (hEvalYes P h1) (not_lt.mp h2) g,
      fun Y hnot g =>
        let ⟨h1, h2⟩ := not_or.mp hnot
        evalPrefix_succ_rel (R := (· ≥ ·)) (fun _ => le_rfl) (fun _ _ _ h₁ h₂ => le_trans h₂ h₁)
          C hm (fun a b hab => C.gateMono g_cur b a hab) F F_new Y (hEvalNo Y h1)
          (not_lt.mp h2) g⟩

end Cslib.Circuits.Monotone.RealWPluck

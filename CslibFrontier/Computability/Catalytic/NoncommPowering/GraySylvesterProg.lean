/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.RegProgTransport
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Catalytic.NoncommPowering.MonicPolyCRT
import CslibFrontier.Computability.Catalytic.NoncommPowering.SylvesterCRT
import CslibFrontier.Tactic.SumRing

/-!
# Section 5b (Upper Bound): Gray–Sylvester Universal `(k + 1)`-Call `ℤ`-Program (`Theorem 34.5`)

Constructs and verifies `thm_34_5_universal_z_program` completely decoupled from the lower-bound
stack: for every `k ≥ 2`, builds an explicit passive-output, `(k + 1)`-unit-call register program
over `ℤ` on `⌈log_2(k + 1)⌉ + 1` total registers computing `x^k` cleanly in `FreeAlg ℤ _` and in
every associative unital ring `R`.
-/

public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Cslib.Catalytic.NoncommPowering

section GraySylvesterUpperBound

/-! ### 1. Non-Commutative Binomial Expansion & Mask Partition Helpers -/

private lemma list_prod_ofFn_succ {R : Type*} [Ring R] {n : ℕ} (f : Fin (n + 1) → R) :
    (List.ofFn f).prod = f 0 * (List.ofFn fun i : Fin n => f i.succ).prod := by
  rw [List.ofFn_succ, List.prod_cons]

/-- Non-commutative expansion of `(a_0 + b_0) * ⋯ * (a_{n-1} + b_{n-1})` in any `[Ring R]`. -/
private lemma noncomm_prod_add {R : Type*} [Ring R] :
    ∀ {n : ℕ} (a b : Fin n → R),
      (List.ofFn fun i => a i + b i).prod =
        ∑ mask : Fin n → Bool, (List.ofFn fun i => if mask i then b i else a i).prod
  | 0, _, _ => by
    have : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun f => funext fun i => Fin.elim0 i⟩
    simp
  | n + 1, a, b => by
    rw [list_prod_ofFn_succ, noncomm_prod_add (fun i => a i.succ) (fun i => b i.succ),
      add_mul, Finset.mul_sum, Finset.mul_sum]
    let eqv : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun f => funext (Fin.cases (by simp) fun _ => by simp) }
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun m' _ => ?_
      rw [list_prod_ofFn_succ]
      simp [eqv]

private lemma noncomm_prod_zsmul {R : Type*} [Ring R] (x : R) :
    ∀ {n : ℕ} (a : Fin n → R) (c : Fin n → ℤ) (mask : Fin n → Bool),
      (List.ofFn fun i => if mask i then c i • x else a i).prod =
        (∏ i : Fin n, if mask i then c i else 1) •
          (List.ofFn fun i => if mask i then x else a i).prod
  | 0, _, _, _ => by simp
  | n + 1, a, c, mask => by
    rw [list_prod_ofFn_succ, list_prod_ofFn_succ, Fin.prod_univ_succ,
      noncomm_prod_zsmul x (fun i => a i.succ) (fun i => c i.succ) (fun i => mask i.succ)]
    cases mask 0
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [mul_smul_comm]
    · simp only [↓reduceIte]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Equivalence splitting a `Fin k → Fin d` index assignment along a Boolean mask. -/
private def splitIdxEquiv {k d : ℕ} (mask : Fin k → Bool) :
    (({ i : Fin k // mask i = false } → Fin d) × ({ i : Fin k // mask i = true } → Fin d)) ≃
      (Fin k → Fin d) where
  toFun p i := if h : mask i = true then p.2 ⟨i, h⟩ else p.1 ⟨i, Bool.eq_false_iff.mpr h⟩
  invFun idx := (fun i => idx i.val, fun i => idx i.val)
  left_inv := fun ⟨_, _⟩ => by ext ⟨i, hi⟩ <;> simp [hi]
  right_inv idx := funext fun i => by by_cases h : mask i = true <;> simp [h]

@[simp] private lemma splitIdxEquiv_apply_false {k d : ℕ} (mask : Fin k → Bool)
    (f₀ : { i : Fin k // mask i = false } → Fin d)
    (f₁ : { i : Fin k // mask i = true } → Fin d)
    (i : Fin k) (hi : mask i = false) :
    splitIdxEquiv mask (f₀, f₁) i = f₀ ⟨i, hi⟩ := by
  simp [splitIdxEquiv, hi]

@[simp] private lemma splitIdxEquiv_apply_true {k d : ℕ} (mask : Fin k → Bool)
    (f₀ : { i : Fin k // mask i = false } → Fin d)
    (f₁ : { i : Fin k // mask i = true } → Fin d)
    (i : Fin k) (hi : mask i = true) :
    splitIdxEquiv mask (f₀, f₁) i = f₁ ⟨i, hi⟩ := by
  simp [splitIdxEquiv, hi]

private lemma sum_fin_split_mask {k : ℕ} (mask : Fin k → Bool) (f : Fin k → ℕ) :
    ∑ i : Fin k, f i =
      (∑ i : { i : Fin k // mask i = false }, f i.val) +
      (∑ i : { i : Fin k // mask i = true }, f i.val) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => mask i = false) f,
    Finset.sum_subtype (p := fun i => mask i = false) _ (fun _ => by simp)]
  congr 1
  rw [show (Finset.univ.filter fun i : Fin k => ¬ mask i = false) =
      Finset.univ.filter (fun i : Fin k => mask i = true) from
        Finset.ext fun i => by cases mask i <;> simp,
    Finset.sum_subtype (p := fun i => mask i = true) _ (fun _ => by simp)]

private lemma prod_fin_true_mask {k : ℕ} (mask : Fin k → Bool) (f : Fin k → ℤ) :
    (∏ i : Fin k, if mask i then f i else 1) =
      ∏ i : { i : Fin k // mask i = true }, f i.val := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => mask i = true),
    Finset.prod_eq_one (s := Finset.univ.filter fun i => ¬ mask i = true)
      (fun i hi => by simp [(Finset.mem_filter.mp hi).2]),
    mul_one, Finset.prod_subtype (p := fun i => mask i = true) _ (fun _ => by simp)]
  exact Finset.prod_congr rfl fun i _ => by simp [i.property]

/-! ### 2. Gray-Code Epoch Walk & `SL_d(ℤ)` Reset Subprograms -/

/-- Monomial word in `FreeMonoid (OtherReg d 0)` associated to a `k`-tuple `idx : Fin k → Fin d`. -/
private def tupleOtherWord {k d : ℕ} (idx : Fin k → Fin d) : FreeMonoid (OtherReg d 0) :=
  FreeMonoid.ofList (List.ofFn fun i => workOtherReg (idx i))

private lemma evalShear_single_tupleOtherWord {R : Type*} [Ring R] {k d : ℕ}
    (idx : Fin k → Fin d) (w : ℤ) (regs : Fin (d + 1) → R) :
    evalShearInAlg (MonoidAlgebra.single (tupleOtherWord idx) w) regs =
      w • (List.ofFn fun i : Fin k => regs (idx i).succ).prod := by
  simp [evalShearInAlg, tupleOtherWord, FreeMonoid.lift_ofList, List.map_ofFn,
    Function.comp_def, workOtherReg, zsmul_eq_mul]

/-- Epoch `u` shear instruction on passive output `R_0` (`Section 5`). -/
private def grayEpochShear {k d : ℕ} (weight : ℕ → ℤ) : RegInstr ℤ d :=
  RegInstr.shear 0
    (∑ idx : Fin k → Fin d,
      MonoidAlgebra.single (tupleOtherWord idx) (weight (∑ i : Fin k, (idx i).val)))

private lemma eval_grayEpochShear {R : Type*} [Ring R] {k d : ℕ} (x : R)
    (weight : ℕ → ℤ) (regs : Fin (d + 1) → R) :
    evalInstrInAlg x (grayEpochShear (k := k) (d := d) weight) regs =
      Function.update regs 0
        (regs 0 + ∑ idx : Fin k → Fin d,
          (weight (∑ i : Fin k, (idx i).val)) •
            (List.ofFn fun i : Fin k => regs (idx i).succ).prod) := by
  simp only [grayEpochShear, evalInstrInAlg]
  congr 2
  unfold evalShearInAlg
  rw [map_sum]
  exact Finset.sum_congr rfl fun idx _ => evalShear_single_tupleOtherWord idx _ regs

/-- Sequential Gray-code prefix walk (`Epochs 0 .. m_steps`, `m_steps` unit calls). -/
private def grayWalkProg {k d : ℕ} (hk_lt : k + 1 ≤ (grayCode d).length)
    (wFn : Fin (k + 1) → ℕ → ℤ) : (m_steps : ℕ) → (hm : m_steps ≤ k) → RegProg ℤ d
  | 0, _ => [grayEpochShear (k := k) (d := d) (wFn ⟨0, Nat.succ_pos k⟩)]
  | u + 1, hm =>
      let prev := grayWalkProg hk_lt wFn u (Nat.le_of_succ_le hm)
      let stepSpec := grayCode_step_diff d u (by omega)
      let j₀ := stepSpec.choose
      let σ := stepSpec.choose_spec.choose
      prev ++ [RegInstr.call j₀.succ σ,
        grayEpochShear (k := k) (d := d) (wFn ⟨u + 1, Nat.lt_succ_of_le hm⟩)]

private lemma grayWalkProg_props {k d : ℕ} (hk_lt : k + 1 ≤ (grayCode d).length)
    (wFn : Fin (k + 1) → ℕ → ℤ) :
    ∀ (u : ℕ) (hu : u ≤ k),
      let P := grayWalkProg hk_lt wFn u hu
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = u ∧
      ∀ {R : Type*} [Ring R] (x : R) (tau : Fin (d + 1) → R),
        (∀ j : Fin d,
          evalProgInAlg x P tau j.succ =
            tau j.succ + ((Bool.toNat (((grayCode d)[u]'(by omega)) j) : ℕ) : ℤ) • x) ∧
        evalProgInAlg x P tau 0 =
          tau 0 + ∑ v : Fin (u + 1), ∑ idx : Fin k → Fin d,
            (wFn ⟨v.val, by omega⟩ (∑ i : Fin k, (idx i).val)) •
              (List.ofFn fun i : Fin k =>
                tau (idx i).succ +
                  ((Bool.toNat (((grayCode d)[v.val]'(by omega)) (idx i)) : ℕ) : ℤ) • x).prod
  | 0, _ => by
    refine ⟨isPassive_shear_zero _, isUnitCall_shear 0 _, rfl, fun x tau => ?_⟩
    simp only [grayWalkProg, evalProgInAlg_cons, evalProgInAlg_nil, eval_grayEpochShear]
    refine ⟨fun j => by simp [grayCode_zero], ?_⟩
    rw [Function.update_self, Fin.sum_univ_one]
    simp [grayCode_zero]
  | u + 1, hu => by
    obtain ⟨hP_prev, hU_prev, hC_prev, hEval_prev⟩ :=
      grayWalkProg_props hk_lt wFn u (Nat.le_of_succ_le hu)
    let stepSpec := grayCode_step_diff d u (by omega)
    let j₀ : Fin d := stepSpec.choose
    let σ : ℤ := stepSpec.choose_spec.choose
    obtain ⟨hσ, hj_diff⟩ := stepSpec.choose_spec.choose_spec
    refine ⟨isPassive_append hP_prev
        (isPassive_append (isPassive_call j₀.succ σ) (isPassive_shear_zero _)),
      isUnitCall_append hU_prev
        (isUnitCall_append (isUnitCall_call j₀.succ hσ) (isUnitCall_shear 0 _)),
      by simp [grayWalkProg, grayEpochShear, RegInstr.isCall, hC_prev],
      fun x tau => ?_⟩
    rcases hEval_prev x tau with ⟨hWork_prev, hOut_prev⟩
    simp only [grayWalkProg, evalProgInAlg_append, evalProgInAlg_cons, evalProgInAlg_nil]
    set st₁ := evalProgInAlg x (grayWalkProg hk_lt wFn u (Nat.le_of_succ_le hu)) tau
    set st₂ := evalInstrInAlg x (RegInstr.call j₀.succ σ) st₁
    have hst₂_work (j : Fin d) : st₂ j.succ =
        tau j.succ + ((Bool.toNat (((grayCode d)[u + 1]'(by omega)) j) : ℕ) : ℤ) • x := by
      by_cases hj : j = j₀
      · subst hj
        rw [show st₂ j₀.succ = st₁ j₀.succ + σ • x from Function.update_self _ _ _,
          hWork_prev j₀, add_assoc, ← add_smul, hj_diff j₀]
        simp [j₀, σ]
      · rw [show st₂ j.succ = st₁ j.succ from
            Function.update_of_ne (fun h => hj (Fin.succ_inj.mp h)) _ _,
          hWork_prev j, hj_diff j,
          ite_eq_right_iff.mpr fun h => (hj h).elim, add_zero]
    rw [eval_grayEpochShear]
    refine ⟨fun j => (Function.update_of_ne (Fin.succ_ne_zero j) _ _).trans (hst₂_work j), ?_⟩
    rw [Function.update_self,
      show st₂ 0 = st₁ 0 from Function.update_of_ne (Fin.succ_ne_zero j₀).symm _ _,
      hOut_prev, add_assoc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 2
    exact Finset.sum_congr rfl fun idx _ => by simp only [Fin.val_last, hst₂_work]

/-- `SL_d(ℤ)` shear sweep over a list `js : List (Fin d)` (`all ≠ j₁`), adding `c • R_{j₁.succ}`
    to each `R_{j.succ}` (`0` oracle calls). -/
private def sweepWorkList {d : ℕ} (j₁ : Fin d) (c : ℤ) :
    (js : List (Fin d)) → (∀ j ∈ js, j ≠ j₁) → RegProg ℤ d
  | [], _ => []
  | j :: rest, hne_all =>
      have hj_ne : j₁.succ ≠ j.succ := fun h =>
        (hne_all j List.mem_cons_self) (Fin.succ_inj.mp h).symm
      linRegShear j.succ j₁.succ hj_ne c ::
        sweepWorkList j₁ c rest (fun i hi => hne_all i (List.mem_cons_of_mem _ hi))

private lemma sweepWorkList_props {d : ℕ} (j₁ : Fin d) (c : ℤ) :
    ∀ (js : List (Fin d)), js.Nodup → ∀ (hne_all : ∀ j ∈ js, j ≠ j₁),
      let P := sweepWorkList j₁ c js hne_all
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = 0 ∧
      ∀ {R : Type*} [Ring R] (x : R) (regs : Fin (d + 1) → R),
        evalProgInAlg x P regs 0 = regs 0 ∧
        (∀ j : Fin d, evalProgInAlg x P regs j.succ =
          if j ∈ js then regs j.succ + c • regs j₁.succ else regs j.succ)
  | [], _, _ => ⟨fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  | j :: rest, hnodup, hne_all => by
    rw [List.nodup_cons] at hnodup
    have hj_ne1 : j ≠ j₁ := hne_all j List.mem_cons_self
    have hj_ne : j₁.succ ≠ j.succ := fun h => hj_ne1 (Fin.succ_inj.mp h).symm
    obtain ⟨hP_r, hU_r, hC_r, hEval_r⟩ :=
      sweepWorkList_props j₁ c rest hnodup.2 (fun i hi => hne_all i (List.mem_cons_of_mem _ hi))
    refine ⟨isPassive_append (linRegShear_isPassive j.succ j₁.succ hj_ne (Fin.succ_ne_zero j₁) c)
        hP_r,
      isUnitCall_append (isUnitCall_shear j.succ _) hU_r,
      by simp [sweepWorkList, linRegShear, RegInstr.isCall, hC_r],
      fun x regs => ?_⟩
    simp only [sweepWorkList, evalProgInAlg_cons, eval_linRegShear]
    set regs' := Function.update regs j.succ (regs j.succ + c • regs j₁.succ)
    rcases hEval_r x regs' with ⟨h0, hwork⟩
    refine ⟨h0.trans (Function.update_of_ne (Fin.succ_ne_zero j).symm _ _), fun i => ?_⟩
    rw [hwork i, show regs' j₁.succ = regs j₁.succ from Function.update_of_ne hj_ne _ _]
    by_cases hij : i = j
    · subst hij
      simp [regs', hnodup.1]
    · simp [regs', hij]

/-- `1`-call `SL_d(ℤ)` shear-reset cleaning all active bit registers after Epoch `k`. -/
private def grayResetProg {d k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k + 1 ≤ (grayCode d).length) :
    RegProg ℤ d :=
  let gk := (grayCode d)[k]'(by omega)
  let j₁ := (grayCode_nonzero_at_pos (d := d) hk1 (by omega)).choose
  let others : List (Fin d) := (List.finRange d).filter fun j => decide (gk j = true ∧ j ≠ j₁)
  have hne_all : ∀ j ∈ others, j ≠ j₁ := fun j hj =>
    (of_decide_eq_true (List.mem_filter.mp hj).2).2
  sweepWorkList j₁ (-1) others hne_all ++
    [RegInstr.call j₁.succ (-1)] ++
    sweepWorkList j₁ 1 others hne_all

private lemma grayResetProg_props {d k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k + 1 ≤ (grayCode d).length) :
    let P_rst := grayResetProg hk1 hk_lt
    P_rst.IsPassive ∧ P_rst.IsUnitCall ∧ P_rst.numCalls = 1 ∧
    ∀ {R : Type*} [Ring R] (x : R) (regs : Fin (d + 1) → R) (tau : Fin (d + 1) → R),
      (∀ j : Fin d, regs j.succ =
        tau j.succ + ((Bool.toNat (((grayCode d)[k]'(by omega)) j) : ℕ) : ℤ) • x) →
      evalProgInAlg x P_rst regs 0 = regs 0 ∧
      (∀ j : Fin d, evalProgInAlg x P_rst regs j.succ = tau j.succ) := by
  set gk := (grayCode d)[k]'(by omega)
  let hspec_j₁ := grayCode_nonzero_at_pos (d := d) hk1 (by omega)
  set j₁ := hspec_j₁.choose
  have hj₁_true : gk j₁ = true := hspec_j₁.choose_spec
  set others : List (Fin d) := (List.finRange d).filter fun j => decide (gk j = true ∧ j ≠ j₁)
  have hothers_nodup : others.Nodup := (List.nodup_finRange d).filter _
  have hne_all : ∀ j ∈ others, j ≠ j₁ := fun j hj =>
    (of_decide_eq_true (List.mem_filter.mp hj).2).2
  have hmem_others : ∀ j : Fin d, j ∈ others ↔ (gk j = true ∧ j ≠ j₁) := fun j => by
    simp [others]
  obtain ⟨hP1, hU1, hC1, hEv1⟩ := sweepWorkList_props j₁ (-1) others hothers_nodup hne_all
  obtain ⟨hP2, hU2, hC2, hEv2⟩ := sweepWorkList_props j₁ 1 others hothers_nodup hne_all
  refine ⟨isPassive_append (isPassive_append hP1 (isPassive_call j₁.succ (-1))) hP2,
    isUnitCall_append (isUnitCall_append hU1 (isUnitCall_call j₁.succ (Or.inr rfl))) hU2,
    by
      dsimp only [grayResetProg]
      rw [numCalls_append, numCalls_append, hC1, hC2]
      simp [RegInstr.isCall],
    fun x regs tau hregs => ?_⟩
  simp only [grayResetProg, evalProgInAlg_append, evalProgInAlg_cons, evalProgInAlg_nil]
  set st₁ := evalProgInAlg x (sweepWorkList j₁ (-1) others hne_all) regs
  set st₂ := evalInstrInAlg x (RegInstr.call j₁.succ (-1)) st₁
  rcases hEv1 x regs with ⟨h0_1, hw_1⟩
  have hst₁_j₁ : st₁ j₁.succ = tau j₁.succ + x := by
    simpa [show j₁ ∉ others from fun hm => hne_all j₁ hm rfl, hregs j₁, hj₁_true] using hw_1 j₁
  have hst₂_j₁ : st₂ j₁.succ = tau j₁.succ := by
    simp [st₂, evalInstrInAlg, hst₁_j₁]
  rcases hEv2 x st₂ with ⟨h0_2, hw_2⟩
  refine ⟨h0_2.trans ((Function.update_of_ne (Fin.succ_ne_zero j₁).symm _ _).trans h0_1),
    fun j => ?_⟩
  rw [hw_2 j, hst₂_j₁]
  by_cases hj1 : j = j₁
  · subst hj1
    simp [show j₁ ∉ others from fun hm => hne_all j₁ hm rfl, hst₂_j₁]
  · rw [show st₂ j.succ = st₁ j.succ from
      Function.update_of_ne (fun h => hj1 (Fin.succ_inj.mp h)) _ _]
    dsimp only [st₁]
    rw [hw_1 j]
    by_cases hgk : gk j = true
    · simp only [show j ∈ others from (hmem_others j).mpr ⟨hgk, hj1⟩, ↓reduceIte, hregs j,
        hregs j₁, hgk, hj₁_true, Bool.toNat_true, Nat.cast_one, one_smul, neg_one_smul]
      abel
    · simp [show j ∉ others from fun h => hgk ((hmem_others j).mp h).1, hregs j,
        Bool.eq_false_iff.mpr hgk]

/-! ### 3. Modular Mask Cancellation & `Theorem 34.5` -/

private lemma single_branch_mask_sum {k d : ℕ} (hd : 0 < d) (hk_lt : k + 1 ≤ (grayCode d).length)
    {Φ : ℤ[X]} (hΦ_mon : Φ.Monic) (hΦ_deg : Φ.natDegree = d)
    {M : ℤ} {lamPoly : Fin (k + 1) → ℤ[X]}
    (hLag : ∀ q ≤ k,
      (∑ u : Fin (k + 1), lamPoly u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ =
        if q = k then C M else 0)
    (mask : Fin k → Bool)
    (tauChoice : { i : Fin k // mask i = false } → Fin d) :
    (∑ u : Fin (k + 1), ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
      (∏ i : { i : Fin k // mask i = true },
        ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
            (xChoice i)) : ℕ) : ℤ)) *
      ((lamPoly u * X ^ ((∑ i : { i : Fin k // mask i = false }, (tauChoice i).val) +
        (∑ i : { i : Fin k // mask i = true }, (xChoice i).val))) %ₘ Φ).coeff 0) =
      if ∀ i : Fin k, mask i = true then M else 0 := by
  set S_tau := ∑ i : { i : Fin k // mask i = false }, (tauChoice i).val
  set q := Fintype.card { i : Fin k // mask i = true }
  have hqk : q ≤ k := by simpa [q] using Fintype.card_subtype_le (fun i : Fin k => mask i = true)
  have hpoly_eq (u : Fin (k + 1)) :
      (∑ xChoice : { i : Fin k // mask i = true } → Fin d,
        (∏ i : { i : Fin k // mask i = true },
          ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
            (xChoice i)) : ℕ) : ℤ)) *
        ((lamPoly u * X ^ (S_tau +
          ∑ i : { i : Fin k // mask i = true }, (xChoice i).val)) %ₘ Φ).coeff 0) =
      ((X ^ S_tau * (lamPoly u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q)) %ₘ Φ).coeff 0 := by
    set gu := (grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt)
    have hexp_pow : (bitPoly gu) ^ q =
        ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
          C (∏ i : { i : Fin k // mask i = true }, ((Bool.toNat (gu (xChoice i)) : ℕ) : ℤ)) *
            X ^ (∑ i : { i : Fin k // mask i = true }, (xChoice i).val) := by
      rw [show (bitPoly gu) ^ q = ∏ _i : { i : Fin k // mask i = true }, bitPoly gu by simp [q]]
      dsimp only [bitPoly]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hexp_pow, Finset.mul_sum, Finset.mul_sum,
      ← AdjoinRoot.modByMonicHom_mk hΦ_mon, map_sum, map_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun xChoice _ => ?_
    set c_x : ℤ := ∏ i : { i : Fin k // mask i = true }, ((Bool.toNat (gu (xChoice i)) : ℕ) : ℤ)
    set S_x : ℕ := ∑ i : { i : Fin k // mask i = true }, (xChoice i).val
    rw [show X ^ S_tau * (lamPoly u * (C c_x * X ^ S_x)) =
        C c_x * (lamPoly u * X ^ (S_tau + S_x)) by
        rw [pow_add]
        ring,
      map_mul, show AdjoinRoot.mk Φ (C c_x) = (c_x : AdjoinRoot Φ) by simp,
      ← zsmul_eq_mul, LinearMap.map_smul, AdjoinRoot.modByMonicHom_mk hΦ_mon,
      Polynomial.smul_eq_C_mul, coeff_C_mul]
  simp_rw [hpoly_eq]
  have hsum_mod : (∑ u : Fin (k + 1),
      ((X ^ S_tau * (lamPoly u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q)) %ₘ Φ).coeff 0) =
    ((X ^ S_tau * ((∑ u : Fin (k + 1), lamPoly u *
      (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ)) %ₘ Φ).coeff 0 := by
    rw [← finsetSum_coeff]
    refine congrArg (fun P : ℤ[X] => P.coeff 0) ?_
    simp_rw [← AdjoinRoot.modByMonicHom_mk hΦ_mon]
    rw [← map_sum, ← map_sum, ← Finset.mul_sum, AdjoinRoot.modByMonicHom_mk hΦ_mon,
      AdjoinRoot.modByMonicHom_mk hΦ_mon, modByMonic_eq_iff_mk_eq hΦ_mon, map_mul, map_mul,
      AdjoinRoot.mk_leftInverse hΦ_mon]
  rw [hsum_mod, hLag q hqk]
  have hq_iff : q = k ↔ ∀ i : Fin k, mask i = true := by
    have h1 := Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin k)))
      (p := fun x : Fin k => mask x = true)
    simpa [q, Fintype.card_subtype] using h1
  by_cases hall : ∀ i : Fin k, mask i = true
  · have hStau0 : S_tau = 0 := Finset.sum_eq_zero fun i _ =>
      (Bool.false_ne_true (i.property.symm.trans (hall i.val))).elim
    simp only [hall, hq_iff.mpr hall, ↓reduceIte, hStau0, pow_zero, one_mul,
      C_modByMonic_of_pos hΦ_mon (hΦ_deg.symm ▸ hd), coeff_C_zero, implies_true]
  · simp [hall, mt hq_iff.mp hall]

private lemma graySylvesterProg_cleanlyComputesPowInAlg {k d : ℕ}
    (hd : 0 < d) (hk_lt : k + 1 ≤ (grayCode d).length) (hk1 : 1 ≤ k)
    {Φ₁ Φ₂ : ℤ[X]} (hΦ₁_mon : Φ₁.Monic) (hΦ₁_deg : Φ₁.natDegree = d)
    (hΦ₂_mon : Φ₂.Monic) (hΦ₂_deg : Φ₂.natDegree = d)
    {M₁ M₂ a₁ a₂ : ℤ} (hbez : a₁ * M₁ + a₂ * M₂ = 1)
    {lamPoly1 lamPoly2 : Fin (k + 1) → ℤ[X]}
    (hLag₁ : ∀ q ≤ k,
      (∑ u : Fin (k + 1), lamPoly1 u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ₁ =
        if q = k then C M₁ else 0)
    (hLag₂ : ∀ q ≤ k,
      (∑ u : Fin (k + 1), lamPoly2 u *
        (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ₂ =
        if q = k then C M₂ else 0)
    (R : Type*) [Ring R] :
    let wFn : Fin (k + 1) → ℕ → ℤ := fun u S =>
      a₁ * ((lamPoly1 u * X ^ S) %ₘ Φ₁).coeff 0 + a₂ * ((lamPoly2 u * X ^ S) %ₘ Φ₂).coeff 0
    CleanlyComputesPowInAlg R (grayWalkProg hk_lt wFn k le_rfl ++ grayResetProg hk1 hk_lt) k := by
  intro wFn x tau
  rcases (grayWalkProg_props hk_lt wFn k le_rfl).2.2.2 x tau with ⟨hWork_w, hOut_w⟩
  rcases (grayResetProg_props hk1 hk_lt).2.2.2 x
    (evalProgInAlg x (grayWalkProg hk_lt wFn k le_rfl) tau) tau hWork_w with ⟨hOut_r, hWork_r⟩
  simp only [evalProgInAlg_append]
  refine ⟨?_, hWork_r⟩
  rw [hOut_r, hOut_w]
  congr 1
  let branchSum (mask : Fin k → Bool)
      (tauChoice : { i : Fin k // mask i = false } → Fin d)
      (f : Fin (k + 1) → ℕ → ℤ) : ℤ :=
    ∑ u : Fin (k + 1), ∑ xChoice : { i : Fin k // mask i = true } → Fin d,
      (∏ i : { i : Fin k // mask i = true },
        ((Bool.toNat (((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
          (xChoice i)) : ℕ) : ℤ)) *
      f u ((∑ i : { i : Fin k // mask i = false }, (tauChoice i).val) +
        (∑ i : { i : Fin k // mask i = true }, (xChoice i).val))
  have hexp : (∑ v : Fin (k + 1), ∑ idx : Fin k → Fin d,
      (wFn v (∑ i : Fin k, (idx i).val)) •
        (List.ofFn fun i : Fin k =>
          tau (idx i).succ +
            ((Bool.toNat (((grayCode d)[v.val]'(by omega)) (idx i)) : ℕ) : ℤ) • x).prod) =
      ∑ mask : Fin k → Bool,
        ∑ tauChoice : { i : Fin k // mask i = false } → Fin d,
          branchSum mask tauChoice wFn •
            (List.ofFn fun i : Fin k =>
              if h : mask i = true then x
              else tau (tauChoice ⟨i, Bool.eq_false_iff.mpr h⟩).succ).prod := by
    simp_rw [noncomm_prod_add, Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, idx]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mask _ => ?_
    conv_lhs => rw [← Equiv.sum_comp (splitIdxEquiv mask), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun tauChoice _ => ?_
    dsimp only [branchSum]
    rw [Finset.sum_comm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun xChoice _ => ?_
    rw [noncomm_prod_zsmul, smul_smul, mul_comm (wFn _ _),
      prod_fin_true_mask mask, sum_fin_split_mask mask]
    congr 1
    · congr 1
      · exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [hi]
      · congr 1
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp [hi])
          (Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp [hi])
    · congr 2
      funext i
      by_cases h : mask i = true <;> simp [h, splitIdxEquiv]
  rw [hexp]
  have hmask_eval (mask : Fin k → Bool)
      (tauChoice : { i : Fin k // mask i = false } → Fin d) :
      branchSum mask tauChoice wFn = if ∀ i : Fin k, mask i = true then 1 else 0 := by
    rw [show branchSum mask tauChoice wFn =
        a₁ * branchSum mask tauChoice (fun u S => ((lamPoly1 u * X ^ S) %ₘ Φ₁).coeff 0) +
        a₂ * branchSum mask tauChoice (fun u S => ((lamPoly2 u * X ^ S) %ₘ Φ₂).coeff 0) by
        sum_ring [branchSum, wFn]]
    dsimp only [branchSum]
    rw [single_branch_mask_sum hd hk_lt hΦ₁_mon hΦ₁_deg hLag₁ mask tauChoice,
      single_branch_mask_sum hd hk_lt hΦ₂_mon hΦ₂_deg hLag₂ mask tauChoice]
    by_cases hall : ∀ i : Fin k, mask i = true <;> simp [hall, hbez]
  simp_rw [hmask_eval]
  let maskAllTrue : Fin k → Bool := fun _ => true
  rw [Finset.sum_eq_single maskAllTrue]
  · have : Unique ({ i : Fin k // maskAllTrue i = false } → Fin d) :=
      ⟨⟨fun ⟨_, hi⟩ => nomatch hi⟩, fun _ => funext fun ⟨_, hi⟩ => nomatch hi⟩
    rw [Fintype.sum_unique]
    simp [maskAllTrue]
  · exact fun mask _ hne => by
      simp [show ¬ (∀ i : Fin k, mask i = true) from fun h => hne (funext h)]
  · exact fun hnot => (hnot (Finset.mem_univ maskAllTrue)).elim

/-- **`Theorem 34.5` (Universal `(k + 1)`-Call Clean Powering Over `ℤ`):**
    For every integer `k ≥ 2`, there exists an explicit passive-output, unit-call clean register
    program `P : RegProg ℤ (Nat.clog 2 (k + 1))` using `⌈log_2(k + 1)⌉ + 1` total registers and
    **exactly `k + 1` unit oracle calls** (`λ_r ∈ {+1, -1}`) that computes `x^k` cleanly in
    `FreeAlg ℤ (Nat.clog 2 (k + 1))` and in **every** associative ring `R` with `1`. -/
theorem thm_34_5_universal_z_program {k : ℕ} (hk : 2 ≤ k) :
    ∃ P : RegProg ℤ (Nat.clog 2 (k + 1)),
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = k + 1 ∧
      CleanlyComputesPowFree P k ∧
      ∀ (R : Type*) [Ring R] [Algebra ℤ R], CleanlyComputesPowInAlg R P k := by
  set d := Nat.clog 2 (k + 1)
  obtain ⟨hd, hk_lt, Φ₁, Φ₂, M₁, M₂, a₁, a₂, lamPoly1, lamPoly2,
    hΦ₁_mon, hΦ₁_deg, hΦ₂_mon, hΦ₂_deg, hbez, hLag₁, hLag₂⟩ :=
    exists_two_modulus_sylvester_crt hk
  let wFn : Fin (k + 1) → ℕ → ℤ := fun u S =>
    a₁ * ((lamPoly1 u * X ^ S) %ₘ Φ₁).coeff 0 + a₂ * ((lamPoly2 u * X ^ S) %ₘ Φ₂).coeff 0
  obtain ⟨hPw_P, hPw_U, hPw_C, -⟩ := grayWalkProg_props.{0} hk_lt wFn k le_rfl
  obtain ⟨hPr_P, hPr_U, hPr_C, -⟩ := grayResetProg_props.{0} (by omega : 1 ≤ k) hk_lt
  exact ⟨grayWalkProg hk_lt wFn k le_rfl ++ grayResetProg (by omega) hk_lt,
    isPassive_append hPw_P hPr_P, isUnitCall_append hPw_U hPr_U,
    by rw [numCalls_append, hPw_C, hPr_C],
    cleanlyComputesPowInAlg_int_inst inferInstance
      (graySylvesterProg_cleanlyComputesPowInAlg hd hk_lt (by omega)
        hΦ₁_mon hΦ₁_deg hΦ₂_mon hΦ₂_deg hbez hLag₁ hLag₂ (FreeAlg ℤ d))
      (genX ℤ d) (initRegsFree ℤ d),
    fun R _ inst => cleanlyComputesPowInAlg_int_inst inst
      (graySylvesterProg_cleanlyComputesPowInAlg hd hk_lt (by omega)
        hΦ₁_mon hΦ₁_deg hΦ₂_mon hΦ₂_deg hbez hLag₁ hLag₂ R)⟩

end GraySylvesterUpperBound
end Cslib.Catalytic.NoncommPowering

end

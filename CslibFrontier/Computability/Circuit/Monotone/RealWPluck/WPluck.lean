/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluckCore
import Mathlib.Tactic.Linarith

/-!
# Deterministic Locally-Pruned Weighted-Max Spread Plucking (`WPluck`)

Iterates the elementary spread-plucking step from
`CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluckCore` by strong induction on
`familyPotential` to assemble a complete `WPluckTrace` (`exists_wpluck_trace`) and proves the
upward-error probability bound (`lemma2_wpluck`) under product Bernoulli distributions
`Ber(p)^U`, extending set-system spread plucking [CavalarKumarRossman2022] to real-valued
weighted-max monotone approximators [Razborov1985], [Pudlak1997].

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.exists_wpluck_trace`: every weighted family of width `≤ ℓ`
  admits a deterministic `WPluckTrace` of at most `familyPotential F_init.dom` steps into a pruned
  `r`-unspread family (`r > 0`).
* `Cslib.Circuits.Monotone.RealWPluck.lemma2_wpluck`: pairs a `WPluckTrace` with zero downward
  error and the factored `Ber(p)^U` upward-error union bound over the `r`-spread link families.

## References

* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds for the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open Cslib.Combinatorics.BernoulliSubset
open scoped BigOperators

private def chainSeq {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    (steps : List (StepData U ℓ r)) (F_end : WeightedFamily U) :
    Fin (steps.length + 1) → WeightedFamily U :=
  fun i => if h : i.val < steps.length then (steps[i.val]'h).famBefore else F_end

private theorem chainSeq_zero_cons {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    (st : StepData U ℓ r) (rest : List (StepData U ℓ r)) (F_end : WeightedFamily U) :
    chainSeq (st :: rest) F_end 0 = st.famBefore := by
  simp only [chainSeq, Fin.val_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
    List.getElem_cons_zero]

private theorem chainSeq_cons_succ {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    (st : StepData U ℓ r) (rest : List (StepData U ℓ r)) (F_end : WeightedFamily U)
    (i : Fin (rest.length + 1)) :
    chainSeq (st :: rest) F_end i.succ = chainSeq rest F_end i := by
  simp only [chainSeq, Fin.val_succ, List.length_cons, Nat.add_lt_add_iff_right,
    List.getElem_cons_succ]

private theorem chainSeq_last {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    (steps : List (StepData U ℓ r)) (F_end : WeightedFamily U) :
    chainSeq steps F_end ⟨steps.length, Nat.lt_succ_self _⟩ = F_end := by
  simp only [chainSeq, lt_self_iff_false, ↓reduceDIte]

private theorem build_wpluck_chain {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 < r) :
    ∀ (F : WeightedFamily U), F.IsPruned → (∀ T ∈ F.dom, T.card ≤ ℓ) →
      ∃ (steps : List (StepData U ℓ r)) (F_end : WeightedFamily U),
        steps.length ≤ familyPotential F.dom ∧
        chainSeq steps F_end 0 = F ∧
        F_end.IsPruned ∧
        (∀ T ∈ F_end.dom, T.card ≤ ℓ) ∧
        IsUnspread r ℓ F_end.dom ∧
        ∀ j : Fin steps.length,
          chainSeq steps F_end ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = (steps[j.val]'j.isLt).famBefore ∧
          chainSeq steps F_end ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
            (steps[j.val]'j.isLt).famAfter := by
  intro F
  induction hpot : familyPotential F.dom using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    intro hpruned hwidth
    by_cases hun : IsUnspread r ℓ F.dom
    · exact ⟨[], F, Nat.zero_le _, rfl, hpruned, hwidth, hun, fun j => Fin.elim0 j⟩
    · obtain ⟨st, hst_before⟩ := exists_wpluck_step hr F hpruned hwidth hun
      have hpd : familyPotential st.famAfter.dom + 1 ≤ familyPotential F.dom :=
        hst_before ▸ st.pot_drop
      obtain ⟨rest, F_end, hlen, hseq0, hend_p, hend_w, hend_u, hlink⟩ :=
        ih (familyPotential st.famAfter.dom) (by omega) st.famAfter rfl
          st.after_pruned st.after_width
      refine ⟨st :: rest, F_end, by simp only [List.length_cons]; omega,
        by rw [chainSeq_zero_cons, hst_before], hend_p, hend_w, hend_u, ?_⟩
      rintro ⟨jval, hj⟩
      cases jval with
      | zero =>
        exact ⟨chainSeq_zero_cons st rest F_end,
          (chainSeq_cons_succ st rest F_end 0).trans hseq0⟩
      | succ k =>
        have hk : k < rest.length := by
          simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hj
        exact ⟨(chainSeq_cons_succ st rest F_end ⟨k, Nat.lt_succ_of_lt hk⟩).trans (hlink ⟨k, hk⟩).1,
          (chainSeq_cons_succ st rest F_end ⟨k + 1, Nat.succ_lt_succ hk⟩).trans (hlink ⟨k, hk⟩).2⟩

private theorem chain_theta_antitone {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    (steps : List (StepData U ℓ r)) (F_end : WeightedFamily U)
    (hlink : ∀ j : Fin steps.length,
      chainSeq steps F_end ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = (steps[j.val]'j.isLt).famBefore ∧
      chainSeq steps F_end ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = (steps[j.val]'j.isLt).famAfter)
    (i j : Fin steps.length) (hij : i ≤ j) :
    (steps[j.val]'j.isLt).theta ≤ (steps[i.val]'i.isLt).theta := by
  have hinv : ∀ k (hk : k < steps.length), i.val ≤ k →
      IsUnspread r ℓ ((steps[k]'hk).famBefore.dom.filter
        (fun T => (steps[i.val]'i.isLt).theta < (steps[k]'hk).famBefore.weight T)) ∧
      (steps[k]'hk).theta ≤ (steps[i.val]'i.isLt).theta := by
    intro k
    induction k with
    | zero =>
      intro hk hik
      have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hik)
      subst hi0
      exact ⟨(steps[0]'hk).strict_gt_unspread, le_rfl⟩
    | succ k ih =>
      intro hk hik
      by_cases heq : i.val = k + 1
      · have hi_eq : i = ⟨k + 1, hk⟩ := Fin.ext heq
        subst hi_eq
        exact ⟨(steps[k + 1]'hk).strict_gt_unspread, le_rfl⟩
      · have hk' : k < steps.length := by omega
        obtain ⟨hun_k, hth_k⟩ := ih hk' (by omega)
        have heq_fam : (steps[k + 1]'hk).famBefore = (steps[k]'hk').famAfter :=
          (hlink ⟨k + 1, hk⟩).1.symm.trans (hlink ⟨k, hk'⟩).2
        have hsub : (steps[k + 1]'hk).famBefore.dom.filter
            (fun T => (steps[i.val]'i.isLt).theta < (steps[k + 1]'hk).famBefore.weight T) ⊆
            (steps[k]'hk').famBefore.dom.filter
              (fun T => (steps[i.val]'i.isLt).theta < (steps[k]'hk').famBefore.weight T) := by
          intro T hT
          obtain ⟨hTdom, hTgt⟩ := Finset.mem_filter.mp (heq_fam ▸ hT)
          obtain ⟨hTbefore, hweq⟩ := (steps[k]'hk').gt_step_sub T hTdom (hth_k.trans_lt hTgt)
          exact Finset.mem_filter.mpr ⟨hTbefore, hweq ▸ hTgt⟩
        have hun_k1 := isUnspread_subset hsub hun_k
        exact ⟨hun_k1, (steps[k + 1]'hk).theta_le_of_unspread _ hun_k1⟩
  exact (hinv j.val j.isLt hij).right

private theorem chain_core_injective {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    (steps : List (StepData U ℓ r)) (F_end : WeightedFamily U)
    (hlink : ∀ j : Fin steps.length,
      chainSeq steps F_end ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = (steps[j.val]'j.isLt).famBefore ∧
      chainSeq steps F_end ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = (steps[j.val]'j.isLt).famAfter)
    (hseq_mono : ∀ (a b : Fin (steps.length + 1)), a ≤ b →
      ∀ x, (chainSeq steps F_end a).eval x ≤ (chainSeq steps F_end b).eval x) :
    Function.Injective (fun j : Fin steps.length => (steps[j.val]'j.isLt).core) := by
  have hlt_ne : ∀ i j : Fin steps.length, i < j →
      (steps[i.val]'i.isLt).core ≠ (steps[j.val]'j.isLt).core := by
    intro i j hij heq_core
    have hth_le := chain_theta_antitone steps F_end hlink i j hij.le
    have hge1 : (steps[i.val]'i.isLt).theta ≤
        (chainSeq steps F_end ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).eval
          (steps[i.val]'i.isLt).core :=
      (hlink i).2 ▸ (steps[i.val]'i.isLt).after_eval_core
    have hge2 := hseq_mono ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hij (steps[i.val]'i.isLt).core
    have hge_eval : (steps[i.val]'i.isLt).theta ≤
        (steps[j.val]'j.isLt).famBefore.eval (steps[j.val]'j.isLt).core := by
      rw [← (hlink j).1, ← heq_core]
      exact hge1.trans hge2
    obtain ⟨K', hK'dom, hK'sub, hK'eq⟩ :=
      (steps[j.val]'j.isLt).famBefore.exists_eq_eval (steps[j.val]'j.isLt).core
    obtain ⟨Tsup, hTsup_dom, hcore_ssub, hTsup_w⟩ := (steps[j.val]'j.isLt).exists_sup_theta
    have hlt_pruned := (steps[j.val]'j.isLt).before_pruned K' hK'dom Tsup hTsup_dom
      (lt_of_le_of_lt hK'sub hcore_ssub)
    linarith
  intro i j heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (hlt_ne i j hlt)
  · rfl
  · exact absurd heq.symm (hlt_ne j i hgt)

/-- Every weighted family `F_init` of width `≤ ℓ` admits a complete deterministic `WPluckTrace`
of at most `familyPotential F_init.dom` elementary steps into a pruned `r`-unspread family
(`r > 0`). -/
theorem exists_wpluck_trace {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 < r)
    (F_init : WeightedFamily U) (hwidth : ∀ T ∈ F_init.dom, T.card ≤ ℓ) :
    Nonempty (WPluckTrace ℓ r F_init) := by
  let F₀ := pruneFamily F_init
  obtain ⟨steps, F_end, hlen, hseq0, hend_p, hend_w, hend_u, hlink⟩ :=
    build_wpluck_chain hr F₀ (pruneFamily_isPruned F_init)
      (fun T hT => hwidth T (pruneFamily_dom_sub F_init hT))
  set seq := chainSeq steps F_end
  have hdom_sub_init : ∀ i : Fin (steps.length + 1), ∀ T ∈ (seq i).dom,
      ∃ T₀ ∈ F_init.dom, T ⊆ T₀ := by
    intro i
    induction hi : i.val generalizing i with
    | zero =>
      rw [show i = 0 from Fin.ext hi, hseq0]
      exact fun T hT => ⟨T, pruneFamily_dom_sub F_init hT, Finset.Subset.rfl⟩
    | succ k ih =>
      intro T hT
      have hk : k < steps.length := by omega
      obtain ⟨hlk_before, hlk_after⟩ := hlink ⟨k, hk⟩
      rw [show i = ⟨k + 1, Nat.succ_lt_succ hk⟩ from Fin.ext hi, hlk_after] at hT
      obtain ⟨T₁, hT₁, hTT₁⟩ := (steps[k]'hk).after_sub_before T hT
      obtain ⟨T₀, hT₀, hT₁T₀⟩ := ih ⟨k, Nat.lt_succ_of_lt hk⟩ rfl T₁ (hlk_before.symm ▸ hT₁)
      exact ⟨T₀, hT₀, hTT₁.trans hT₁T₀⟩
  have hstep_mono : ∀ j : Fin steps.length, ∀ x : Finset U,
      (seq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).eval x ≤
        (seq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).eval x := fun j x => by
    rw [(hlink j).1, (hlink j).2]
    exact (steps[j.val]'j.isLt).step_mono x
  refine ⟨{
    steps := steps.length
    seq := seq
    core := fun j => (steps[j.val]'j.isLt).core
    link := fun j => (steps[j.val]'j.isLt).link
    linkSize := fun j => (steps[j.val]'j.isLt).linkSize
    theta := fun j => (steps[j.val]'j.isLt).theta
    steps_le := hlen.trans (pruneFamily_potential_le F_init)
    init_eval := fun x => by rw [hseq0, pruneFamily_eval]
    seq_pruned := fun i => by
      dsimp only [seq, chainSeq]
      split_ifs with hi
      · exact (steps[i.val]'hi).before_pruned
      · exact hend_p
    seq_width := fun i => by
      dsimp only [seq, chainSeq]
      split_ifs with hi
      · exact (steps[i.val]'hi).before_width
      · exact hend_w
    dom_sub_init := hdom_sub_init
    out_unspread := by simpa only [seq, chainSeq_last] using hend_u
    step_mono := hstep_mono
    core_card_lt := fun j => (steps[j.val]'j.isLt).core_card_lt
    linkSize_ge := fun j => (steps[j.val]'j.isLt).linkSize_ge
    linkSize_le := fun j => (steps[j.val]'j.isLt).linkSize_le
    link_disjoint := fun j => (steps[j.val]'j.isLt).link_disjoint
    link_uniform := fun j => (steps[j.val]'j.isLt).link_uniform
    link_spread := fun j => (steps[j.val]'j.isLt).link_spread
    step_upward := fun j y hlt => by
      rw [(hlink j).1, (hlink j).2] at hlt
      exact (steps[j.val]'j.isLt).step_upward y hlt
    theta_antitone := chain_theta_antitone steps F_end hlink
    core_injective := chain_core_injective steps F_end hlink fun _ _ hab x =>
      (Fin.monotone_iff_le_succ (f := fun i => (seq i).eval x)).mpr (fun j => hstep_mono j x) hab
  }⟩

private theorem exists_step_lt_of_lt {m : ℕ} (f : Fin (m + 1) → ℝ)
    (hlt : f 0 < f ⟨m, Nat.lt_succ_self m⟩) :
    ∃ j : Fin m, f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ <
      f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
  induction m with
  | zero => exact absurd hlt (lt_irrefl _)
  | succ m ih =>
    by_cases hlast :
        f ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ < f ⟨m + 1, Nat.lt_succ_self _⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
    · obtain ⟨j, hj⟩ := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (hlt.trans_le (not_lt.mp hlast))
      exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩

/-- **Deterministic Locally-Pruned Weighted-Max Spread Plucking (`WPluck`).**
Every weighted family `F_init` of width `≤ ℓ` admits a `WPluckTrace` of `L ≤ Φ(F_init)`
elementary steps into a pruned `r`-unspread weighted family `F_out` with zero downward error,
`r`-spread upward-error links, monotone thresholds, pairwise distinct cores, and the `Ber(p)^U`
upward-error probability bound. -/
theorem lemma2_wpluck {U : Type*} [Fintype U] [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 < r)
    (F_init : WeightedFamily U) (hwidth : ∀ T ∈ F_init.dom, T.card ≤ ℓ) :
    ∃ tr : WPluckTrace ℓ r F_init,
      (∀ x : Finset U, F_init.eval x ≤ (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval x) ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        bernProb Finset.univ p
            (fun Y => F_init.eval Y < (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval Y) ≤
          ∑ j : Fin tr.steps,
            p ^ (tr.core j).card *
              bernProb Finset.univ p (fun Y => ∀ A ∈ tr.link j, ¬ A ⊆ Y) := by
  obtain ⟨tr⟩ := exists_wpluck_trace hr F_init hwidth
  refine ⟨tr, fun x => tr.init_eval x ▸
      (Fin.monotone_iff_le_succ (f := fun i => (tr.seq i).eval x)).mpr
        (fun j => tr.step_mono j x) (Fin.zero_le _),
    fun p hp0 hp1 => ?_⟩
  have himp : ∀ Y : Finset U,
      F_init.eval Y < (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval Y →
      ∃ j : Fin tr.steps, tr.core j ⊆ Y ∧ ∀ A ∈ tr.link j, ¬ A ⊆ Y := fun Y hlt =>
    let ⟨j, hj⟩ := exists_step_lt_of_lt (fun i => (tr.seq i).eval Y) (tr.init_eval Y ▸ hlt)
    ⟨j, tr.step_upward j Y hj⟩
  calc bernProb Finset.univ p
        (fun Y => F_init.eval Y < (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval Y)
      ≤ bernProb Finset.univ p
          (fun Y => ∃ j : Fin tr.steps, tr.core j ⊆ Y ∧ ∀ A ∈ tr.link j, ¬ A ⊆ Y) :=
        bernProb_mono hp0 hp1 fun Y _ => himp Y
    _ ≤ ∑ j : Fin tr.steps,
          bernProb Finset.univ p (fun Y => tr.core j ⊆ Y ∧ ∀ A ∈ tr.link j, ¬ A ⊆ Y) :=
        (bernProb_congr fun _ _ => by simp only [Finset.mem_univ, true_and]).symm.trans_le
          (bernProb_exists_le Finset.univ Finset.univ hp0 hp1 _)
    _ = ∑ j : Fin tr.steps,
          p ^ (tr.core j).card *
            bernProb Finset.univ p (fun Y => ∀ A ∈ tr.link j, ¬ A ⊆ Y) :=
        Finset.sum_congr rfl fun j _ =>
          bernProb_subset_and_of_forall_insert (Finset.subset_univ _) p fun v hv R =>
            forall₂_congr fun A hA => not_congr
              (Finset.subset_insert_iff_of_notMem
                (Finset.disjoint_right.mp (tr.link_disjoint j A hA) hv))

end Cslib.Circuits.Monotone.RealWPluck

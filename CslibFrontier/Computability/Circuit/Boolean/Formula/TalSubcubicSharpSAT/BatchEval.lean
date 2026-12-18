/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.BitString.Agree
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.Finset.DecodeFinEquiv
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `#SAT` preservation, asymptotic regime, and trajectory bounds for Tal `#FormulaSAT`

Semantic `#SAT` preservation and bad-node bounds (`shrinkRound_spec`), distinct-formula counting
after radix-sort deduplication (`talFinalStage_eq`, `talFinalUniq_length_le`), asymptotic parameter
existence (`exists_talParamsOK`), and multi-round trajectory/branch-size bounds
(`shrinkRound_trajectory`, `talSharpSAT_eq_satCount`, `talSharpSAT_le_two_pow`,
`talSharpSAT_branch_bounds`).

## Main definitions

* `GoodNodeInv`: semantic invariant for a surviving active formula node.
* `TalParamsOK`: bundled asymptotic parameter regime for a given `q ≥ 17`.
* `talSrCost`: one-round step cost expression for `shrinkRound q C_nat`.

## Main results

* `shrinkRound_spec`: single-round semantic `#SAT` preservation, `GoodNodeInv` preservation, and
  McDiarmid bad-node tail bound for `shrinkRound`.
* `talFinalStage_eq`, `talFinalUniq_length_le`: exact `#SAT` preservation and distinct-formula
  cardinality bound for the final radix-sort deduplication stage.
* `exists_talParamsOK`: existence of valid asymptotic parameters for every `q ≥ 17`.
* `exists_tal_hastad_shrinkage_const`: instantiates Håstad's shrinkage bound at
  `p = 1 / 2 ^ talA n` into the integer-constant bound required by `talSharpSAT`.
* `shrinkRound_trajectory`: multi-round invariant, halting leaf-size bound, and deduplicated leaf
  volume bound across `Nat.log 2 (n + 4)` iterations of `shrinkRound`.
* `talSharpSAT_eq_satCount`, `talSharpSAT_le_two_pow`: exact `#SAT` correctness and `2 ^ n` bound
  for `talSharpSAT`.
* `talSharpSAT_branch_bounds`: multi-round list-size, leaf-size, and bit-length trajectory bounds
  driving the native `ComputableInOWithOutput` upper bound.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function
open scoped BigOperators

private theorem iterate_flatMap_eq {α : Type} (pass : List α → List α) (step : α → List α)
    (hpass : ∀ l, pass l = l.flatMap step) (k : ℕ) (L : List α) :
    pass^[k] L = L.flatMap fun p => pass^[k] [p] := by
  induction k generalizing L with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, hpass, ih, List.flatMap_assoc]
    refine List.flatMap_congr fun p _ => ?_
    rw [Function.iterate_succ_apply, hpass, List.flatMap_singleton, ih]

private theorem restrictNnfToks_single_spec {n : ℕ} (vi : Fin n) (b : Bool) (H : DMFormula n) :
    let ρ : PartialAssignment (Fin n) := fun i => if i = vi then some b else none
    let Hb := nnfSimplify (nnfRestrict ρ H)
    restrictNnfToks [(vi.val, b)] (nnfToTokens H) = nnfToTokens Hb ∧
    Hb.IsConstOrNoConst ∧
    Hb.leafSize ≤ H.leafSize ∧
    (∀ i : Fin n, Hb.occ i ≤ H.occ i) ∧
    Hb.occ vi = 0 ∧
    (∀ x : BitString n, Hb.eval x = H.eval (Function.update x vi b)) := by
  intro ρ Hb
  have hρ : ∀ i : Fin n,
      (([(vi.val, b)].find? fun p => decide (p.1 = i.val)).map Prod.snd) = ρ i := fun i => by
    by_cases hi : i = vi
    · subst hi; simp [ρ]
    · simp [ρ, hi, show vi.val ≠ i.val from fun h => hi (Fin.ext h.symm)]
  refine ⟨restrictNnfToks_eq ρ [(vi.val, b)] hρ H, nnfSimplify_isConstOrNoConst _,
    (leafSize_nnfSimplify_le _).trans (leafSize_nnfRestrict_le _ _),
    fun i => (occ_nnfSimplify_le i _).trans (occ_nnfRestrict_le ρ i H),
    Nat.le_zero.1 ((occ_nnfSimplify_le vi _).trans
      (by rw [occ_nnfRestrict_eq_zero ρ (by simp [ρ]) H])),
    fun x => by
      rw [eval_nnfSimplify, eval_nnfRestrict]
      congr 1; funext j; by_cases hj : j = vi <;> simp [ρ, hj, PartialAssignment.fill]⟩

private theorem restrictNnfToks_single_cons_spec {n : ℕ} {v : ℕ} {vs : List ℕ}
    (hvlt : v < n) (b : Bool) (H : DMFormula n)
    (hvars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ v :: vs) :
    let vi : Fin n := ⟨v, hvlt⟩
    let Hb := nnfSimplify (nnfRestrict (fun i => if i = vi then some b else none) H)
    restrictNnfToks [(v, b)] (nnfToTokens H) = nnfToTokens Hb ∧
    Hb.IsConstOrNoConst ∧
    Hb.leafSize ≤ H.leafSize ∧
    (∀ i : Fin n, Hb.occ i ≤ H.occ i) ∧
    (∀ i : Fin n, Hb.occ i ≠ 0 → i.val ∈ vs) ∧
    (∀ x : BitString n, Hb.eval x = H.eval (Function.update x vi b)) := by
  intro vi Hb
  obtain ⟨htok, hcf, hsz, hdeg, hvi0, hev⟩ := restrictNnfToks_single_spec vi b H
  refine ⟨htok, hcf, hsz, hdeg, fun i hi => ?_, hev⟩
  have hne : i ≠ vi := fun h => hi (h ▸ hvi0)
  exact (List.mem_cons.1 (hvars i fun h0 => hi (Nat.le_zero.1 ((hdeg i).trans h0.le)))).resolve_left
    fun h => hne (Fin.ext h)

private theorem two_pow_mul_satCountOnVars {n : ℕ} :
    ∀ (vars : List ℕ) (H : DMFormula n),
      vars.Nodup → (∀ u ∈ vars, u < n) →
      (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars) →
      2 ^ (n - vars.length) * satCountOnVars vars (nnfToTokens H) =
        #{x : BitString n | H.eval x = true} := by
  intro vars
  induction vars with
  | nil =>
    intro H _ _ hvars
    have hconst : ∀ x : BitString n, H.eval x = evalNnfToks [] (nnfToTokens H) := fun x => by
      rw [evalNnfToks_eq H (fun _ => false) [] (fun _ => by simp)]
      exact dependsOn_nnf_of_occ_zero (S := ∅)
        (fun i _ => by
          by_contra h0
          exact List.not_mem_nil (hvars i h0))
        (fun _ hi => by simp at hi)
    simp only [List.length_nil, Nat.sub_zero, satCountOnVars]
    cases hc : evalNnfToks [] (nnfToTokens H)
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
      exact (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ => by
        rw [hconst x, hc]; decide)).symm
    · simp only [↓reduceIte, mul_one]
      have hall : Finset.univ.filter (fun x : BitString n => H.eval x = true) = Finset.univ := by
        ext x; simp [hconst x, hc]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  | cons v vs ih =>
    intro H hnd hlt hvars
    rw [List.nodup_cons] at hnd
    have hvlt : v < n := hlt v (List.mem_cons_self ..)
    let vi : Fin n := ⟨v, hvlt⟩
    have hvlen : (v :: vs).length ≤ n :=
      (card_decodeFinEquiv (e := Equiv.refl (Fin n)) (List.nodup_cons.2 hnd) hlt).symm.trans_le
        ((card_le_univ _).trans_eq (Fintype.card_fin n))
    have hbranch : ∀ b : Bool,
        2 ^ (n - vs.length) * satCountOnVars vs (restrictNnfToks [(v, b)] (nnfToTokens H)) =
          #{x : BitString n | H.eval (Function.update x vi b) = true} := fun b => by
      obtain ⟨htok, _, _, _, hHb_vars, hHb_ev⟩ := restrictNnfToks_single_cons_spec hvlt b H hvars
      rw [htok, ih _ hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hHb_vars]
      congr 1
      ext x
      simp [hHb_ev, vi]
    have hpow : 2 ^ (n - vs.length) = 2 * 2 ^ (n - (v :: vs).length) := by
      rw [show n - vs.length = n - (v :: vs).length + 1 by
        simp only [List.length_cons] at hvlen ⊢
        omega, pow_succ']
    have h0 := hbranch false
    have h1 := hbranch true
    have hadd : #{x : BitString n | H.eval (Function.update x vi false) = true} +
        #{x : BitString n | H.eval (Function.update x vi true) = true} =
        2 * #{x : BitString n | H.eval x = true} := by
      simpa only [Finset.card_filter, Finset.sum_add_distrib, two_mul] using
        sum_update_false_add_update_true vi
          (fun x : BitString n => if H.eval x = true then 1 else 0)
    rw [hpow] at h0 h1
    simp only [satCountOnVars]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)

private theorem bruteForceWeighted_eq (steps : ℕ) :
    ∀ L : List WeightedNode, (∀ p ∈ L, p.vars.length = steps) →
      bruteForceWeighted steps L =
        (L.map fun p => p.weight * satCountOnVars p.vars p.toks).sum := by
  induction steps with
  | zero =>
    intro L hL
    unfold bruteForceWeighted
    simp only [Function.iterate_zero, id_eq]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hnil : p.vars = [] := List.eq_nil_of_length_eq_zero (hL p hp)
    rw [hnil, satCountOnVars]
    cases evalNnfToks [] p.toks <;> simp
  | succ s ih =>
    intro L hL
    unfold bruteForceWeighted
    rw [Function.iterate_succ_apply]
    have hlen' : ∀ q ∈ branchWeightedPass L, q.vars.length = s := by
      intro q hq
      obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.1 hq
      have hpl := hL p hp
      cases hvs : p.vars with
      | nil => simp [hvs] at hpl
      | cons v vs =>
        simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hqp
        rcases hqp with rfl | rfl <;> simp [hvs] at hpl ⊢ <;> omega
    have h1 := ih (branchWeightedPass L) hlen'
    unfold bruteForceWeighted at h1
    rw [h1]
    clear h1 hlen' ih
    induction L with
    | nil => rfl
    | cons p ps ihL =>
      have hpl := hL p (List.mem_cons_self ..)
      cases hvs : p.vars with
      | nil => simp [hvs] at hpl
      | cons v vs =>
        simp only [branchWeightedPass, List.flatMap_cons, branchWeightedStep,
          hvs, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, satCountOnVars, mul_add]
        have := ihL (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        dsimp only [branchWeightedPass] at this
        omega

/-- Literal degree counted in `nnfToTokens H` matches `DMFormula.occ i H`. -/
private theorem varDegToks_nnfToTokens {n : ℕ} (i : Fin n) (H : DMFormula n) :
    varDegToks i.val (nnfToTokens H) = H.occ i := by
  induction H with
  | const c => cases c <;> simp [varDegToks, nnfToTokens, DMFormula.occ]
  | lit j p =>
    by_cases hji : j = i
    · subst hji; cases p <;> simp [varDegToks, nnfToTokens, DMFormula.occ]
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      cases p <;> simp [varDegToks, nnfToTokens, DMFormula.occ, hji, hne]
  | and A B ihA ihB =>
    simp only [varDegToks, nnfToTokens, List.cons_append, List.countP_cons, List.countP_append,
      DMFormula.occ, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, decide_false,
      Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ihA ihB ⊢
    omega
  | or A B ihA ihB =>
    simp only [varDegToks, nnfToTokens, List.cons_append, List.countP_cons, List.countP_append,
      DMFormula.occ, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, decide_false,
      Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ihA ihB ⊢
    omega

/-- Semantic invariant for a surviving good node on `n` total variables with `nCur` active
variables and leaf size `≤ lCur`. -/
@[expose]
def GoodNodeInv (n nCur lCur : ℕ) (node : FormulaNode) : Prop :=
  ∃ H : DMFormula n,
    node.toks = nnfToTokens H ∧ H.IsConstOrNoConst ∧
    H.leafSize ≤ lCur ∧ node.vars.length = nCur ∧ node.vars.Nodup ∧
    (∀ u ∈ node.vars, u < n) ∧ (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ node.vars)

private theorem eraseDupsBy_append_take {l₁ l₂ : List ℕ} (hnd : l₁.Nodup) :
    ((l₁ ++ l₂).eraseDupsBy fun a b => decide (a = b)).take l₁.length = l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.cons_append, List.eraseDupsBy_cons, List.length_cons, List.take_succ_cons]
    congr 1
    rw [List.filter_append, List.filter_eq_self.2 fun y hy => by
      simp [show y ≠ x from fun h => hnd.1 (h ▸ hy)]]
    exact ih hnd.2

/-- Heavy/light variable partition specification for `splitHeavyNode`. -/
private theorem splitHeavyNode_spec {n nCur lCur : ℕ}
    {node : FormulaNode} (hinv : GoodNodeInv n nCur lCur node) :
    let hCnt := nCur / 10
    let dMax := 10 * lCur / nCur
    let res := splitHeavyNode hCnt dMax node
    res.heavyVars.length = hCnt ∧ res.lightVars.length = nCur - hCnt ∧
    res.heavyVars.Nodup ∧ res.lightVars.Nodup ∧
    (∀ u, u ∈ res.heavyVars → u ∉ res.lightVars) ∧
    (∀ u, u ∈ res.heavyVars ∨ u ∈ res.lightVars ↔ u ∈ node.vars) ∧
    (∀ u ∈ res.lightVars, varDegToks u node.toks ≤ dMax) := by
  classical
  obtain ⟨H, htok, _, hHL, hlen, hnd, hlt, _⟩ := hinv
  intro hCnt dMax
  dsimp only [splitHeavyNode]
  set heavyCand := node.vars.filter fun v => decide (dMax < varDegToks v node.toks)
  set ded := (heavyCand ++ node.vars).eraseDupsBy fun a b => decide (a = b)
  set hv := ded.take hCnt
  set vL := node.vars.filter fun v => !(hv.contains v)
  have hcand_nd : heavyCand.Nodup := hnd.filter _
  have hcand_sub : ∀ u ∈ heavyCand, u ∈ node.vars := fun u hu => (List.mem_filter.1 hu).1
  have hcand_le : heavyCand.length ≤ hCnt := by
    rcases Nat.eq_zero_or_pos nCur with rfl | hnCur_pos
    · simp [heavyCand, List.eq_nil_of_length_eq_zero hlen]
    have hsum_cand : heavyCand.length * (dMax + 1) ≤ lCur :=
      calc heavyCand.length * (dMax + 1)
          = ∑ _i ∈ decodeFinEquiv (Equiv.refl (Fin n)) heavyCand, (dMax + 1) := by
              rw [Finset.sum_const, smul_eq_mul,
                card_decodeFinEquiv hcand_nd fun u hu => hlt u (hcand_sub u hu)]
        _ ≤ ∑ i ∈ decodeFinEquiv (Equiv.refl (Fin n)) heavyCand, varDegToks i.val node.toks :=
              Finset.sum_le_sum fun i hi =>
                of_decide_eq_true (List.mem_filter.1 (mem_decodeFinEquiv.1 hi)).2
        _ ≤ ∑ i : Fin n, varDegToks i.val node.toks :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ ≤ lCur := by
              rw [htok]
              simp_rw [varDegToks_nnfToTokens]
              rwa [DMFormula.sum_occ_eq_leafSize]
    have h1 : 10 * lCur < (dMax + 1) * nCur := by
      have := Nat.lt_mul_div_succ (10 * lCur) hnCur_pos
      dsimp only [dMax]; nlinarith
    have h3 : (dMax + 1) * nCur < (dMax + 1) * (10 * (hCnt + 1)) :=
      Nat.mul_lt_mul_of_pos_left (by dsimp only [hCnt]; omega) (Nat.succ_pos _)
    by_contra hgt
    have := Nat.mul_le_mul_right (dMax + 1) (show hCnt + 1 ≤ heavyCand.length by omega)
    nlinarith
  have hded_nd : ded.Nodup := List.nodup_eraseDupsBy_eq _
  have hded_mem : ∀ u, u ∈ ded ↔ u ∈ node.vars := fun u => by
    simp only [ded, List.mem_eraseDupsBy_eq, List.mem_append]
    exact ⟨fun h => h.elim (hcand_sub u) id, Or.inr⟩
  have hded_len : ded.length = nCur :=
    ((List.perm_ext_iff_of_nodup hded_nd hnd).2 hded_mem).length_eq.trans hlen
  have hh_len : hv.length = hCnt := by simp only [hv, List.length_take, hded_len, hCnt]; omega
  have hh_nd : hv.Nodup := (List.take_sublist _ _).nodup hded_nd
  have hdisj : ∀ u, u ∈ hv → u ∉ vL := fun u hu hvL => by
    have h2 := (List.mem_filter.1 hvL).2
    rw [List.contains_iff_mem.2 hu] at h2; cases h2
  have hor : ∀ u, u ∈ hv ∨ u ∈ vL ↔ u ∈ node.vars := fun u =>
    ⟨fun h => h.elim (fun hu => (hded_mem u).1 (List.mem_of_mem_take hu))
      fun h2 => (List.mem_filter.1 h2).1, fun hu => by
        by_cases h1 : u ∈ hv
        · exact Or.inl h1
        · exact Or.inr (List.mem_filter.2 ⟨hu, by simp [h1]⟩)⟩
  have hvL_len : vL.length = nCur - hCnt := by
    have hnd_app : (hv ++ vL).Nodup := List.nodup_append.2 ⟨hh_nd, hnd.filter _, fun a ha b hb h =>
      hdisj a ha (h ▸ hb)⟩
    have hsum_len : (hv ++ vL).length = nCur :=
      ((List.perm_ext_iff_of_nodup hnd_app hnd).2 fun u => by
        simp only [List.mem_append, hor]).length_eq.trans hlen
    rw [List.length_append, hh_len] at hsum_len; omega
  have hdeg : ∀ u ∈ vL, varDegToks u node.toks ≤ dMax := fun u hu => by
    by_contra hgt
    have hcm : u ∈ heavyCand := List.mem_filter.2 ⟨(List.mem_filter.1 hu).1,
      decide_eq_true (by omega)⟩
    rw [← eraseDupsBy_append_take (l₂ := node.vars) hcand_nd] at hcm
    exact hdisj u ((List.take_prefix_take_left hcand_le).subset hcm) hu
  exact ⟨hh_len, hvL_len, hh_nd, hnd.filter _, hdisj, hor, hdeg⟩

private theorem satCountOnVars_congr_set {n : ℕ} {vars₁ vars₂ : List ℕ} (H : DMFormula n)
    (hnd₁ : vars₁.Nodup) (hnd₂ : vars₂.Nodup)
    (hlt₁ : ∀ u ∈ vars₁, u < n) (hlt₂ : ∀ u ∈ vars₂, u < n)
    (hlen : vars₁.length = vars₂.length)
    (hv₁ : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars₁)
    (hv₂ : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars₂) :
    satCountOnVars vars₁ (nnfToTokens H) = satCountOnVars vars₂ (nnfToTokens H) := by
  have h1 := two_pow_mul_satCountOnVars vars₁ H hnd₁ hlt₁ hv₁
  have h2 := two_pow_mul_satCountOnVars vars₂ H hnd₂ hlt₂ hv₂
  rw [hlen] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (h1.trans h2.symm)

/-- Renaming active variables to `0, …, vars.length - 1` preserves `satCountOnVars`. -/
private theorem satCountOnVars_rename {n : ℕ} {vars : List ℕ} (H : DMFormula n)
    (hnd : vars.Nodup) (hlt : ∀ u ∈ vars, u < n)
    (hvars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vars) :
    satCountOnVars (List.range vars.length) (renameNnfToks vars (nnfToTokens H)) =
      satCountOnVars vars (nnfToTokens H) := by
  classical
  cases hve : vars with
  | nil =>
    have hren : renameNnfToks [] (nnfToTokens H) = nnfToTokens (nnfRename id H) :=
      nnfToTokens_rename_eq id H [].idxOf fun i hi => absurd (hve ▸ hvars i hi) List.not_mem_nil
    simp only [List.length_nil, List.range_zero, satCountOnVars, hren]
    rw [evalNnfToks_eq (nnfRename id H) (fun _ => false) [] (fun _ => by simp),
      evalNnfToks_eq H (fun _ => false) [] (fun _ => by simp), eval_nnfRename]
    rfl
  | cons v0 vs0 =>
    rw [← hve]
    have hm_pos : 0 < vars.length := by simp [hve]
    let m := vars.length
    let σ : Fin n → Fin m := fun i =>
      if h : i.val ∈ vars then ⟨vars.idxOf i.val, List.idxOf_lt_length_of_mem h⟩ else ⟨0, hm_pos⟩
    let Hloc : DMFormula m := nnfRename σ H
    have hren : renameNnfToks vars (nnfToTokens H) = nnfToTokens Hloc :=
      nnfToTokens_rename_eq σ H vars.idxOf fun i hi => by simp [σ, hvars i hi]
    have h1 := two_pow_mul_satCountOnVars (List.range m) Hloc List.nodup_range
      (fun u hu => List.mem_range.1 hu) (fun i _ => List.mem_range.2 i.isLt)
    simp only [List.length_range, Nat.sub_self, pow_zero, one_mul] at h1
    have h2 := two_pow_mul_satCountOnVars vars H hnd hlt hvars
    let proj : BitString n → BitString m := fun x j =>
      x ⟨vars[j.val], hlt _ (List.getElem_mem j.isLt)⟩
    let varSet := decodeFinEquiv (Equiv.refl (Fin n)) vars
    have heval : ∀ x : BitString n, Hloc.eval (proj x) = H.eval x := fun x => by
      rw [eval_nnfRename]
      refine dependsOn_nnf_of_occ_zero (S := varSet)
        (fun i hi => by_contra fun h0 => hi (mem_decodeFinEquiv.2 (hvars i h0)))
        fun i hi => ?_
      have him : i.val ∈ vars := mem_decodeFinEquiv.1 hi
      simp only [Function.comp_apply, proj, σ, him, ↓reduceDIte]
      exact congrArg x (Fin.ext (List.getElem_idxOf _))
    have hcard_eq : #{x : BitString n | H.eval x = true} =
        2 ^ (n - m) * #{y : BitString m | Hloc.eval y = true} := by
      rw [Finset.card_eq_sum_card_fiberwise (f := proj)
          (t := Finset.univ.filter fun y : BitString m => Hloc.eval y = true) fun x hx => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rwa [heval]]
      have hfib : ∀ y ∈ Finset.univ.filter (fun y : BitString m => Hloc.eval y = true),
          ((Finset.univ.filter fun x : BitString n => H.eval x = true).filter
            fun x => proj x = y).card = 2 ^ (n - m) := fun y hy => by
        have hf : (Finset.univ.filter fun x : BitString n => H.eval x = true).filter
              (fun x => proj x = y) =
            Finset.univ.filter fun x : BitString n => ∀ i ∉ varSetᶜ, x i = y (σ i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not,
            varSet, mem_decodeFinEquiv, Equiv.refl_apply]
          refine ⟨fun ⟨_, hxy⟩ i him => ?_, fun hx => ?_⟩
          · rw [← hxy]
            simp only [proj, σ, him, ↓reduceDIte]
            exact congrArg x (Fin.ext (List.getElem_idxOf _).symm)
          · have hp : proj x = y := funext fun j => by
              have hmem := List.getElem_mem j.isLt
              simpa only [proj, σ, hmem, ↓reduceDIte, hnd.idxOf_getElem j.val j.isLt] using
                hx ⟨vars[j.val], hlt _ hmem⟩ hmem
            exact ⟨(heval x).symm ▸ hp ▸ (Finset.mem_filter.1 hy).2, hp⟩
        rw [hf, card_filter_forall_notMem_eq, Finset.card_compl, Fintype.card_fin,
          card_decodeFinEquiv hnd hlt]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [hren, h1]
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (n - m)) (by rw [h2, hcard_eq])

/-- Exact branching invariant for `heavyBranchPass^[hv.length]` on a single `HeavyNode`. -/
private theorem heavyBranchPass_spec {n : ℕ} :
    ∀ (hv vL : List ℕ) (H : DMFormula n),
      H.IsConstOrNoConst →
      (hv ++ vL).Nodup → (∀ u ∈ hv ++ vL, u < n) →
      (∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ hv ++ vL) →
      let out := heavyBranchPass^[hv.length] [⟨hv, vL, nnfToTokens H⟩]
      out.length = 2 ^ hv.length ∧
      (∀ q ∈ out, q.heavyVars = [] ∧ q.lightVars = vL ∧
        ∃ H' : DMFormula n, q.toks = nnfToTokens H' ∧
          H'.IsConstOrNoConst ∧
          H'.leafSize ≤ H.leafSize ∧
          (∀ i : Fin n, H'.occ i ≤ H.occ i) ∧
          (∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ vL)) ∧
      (out.map fun q => satCountOnVars q.lightVars q.toks).sum =
        satCountOnVars (hv ++ vL) (nnfToTokens H) := by
  intro hv
  induction hv with
  | nil =>
    intro vL H hcf _ _ hvars
    refine ⟨rfl, fun q hq => ?_, rfl⟩
    simp only [List.length_nil, Function.iterate_zero, id_eq, List.mem_singleton] at hq; subst hq
    exact ⟨rfl, rfl, H, rfl, hcf, le_rfl, fun _ => le_rfl, fun i hi => by simpa using hvars i hi⟩
  | cons v vs ih =>
    intro vL H _ hnd hlt hvars
    simp only [List.cons_append, List.nodup_cons] at hnd
    have hvlt : v < n := hlt v (List.mem_cons_self ..)
    have hstep : heavyBranchPass^[vs.length + 1] [⟨v :: vs, vL, nnfToTokens H⟩] =
        heavyBranchPass^[vs.length] [⟨vs, vL, restrictNnfToks [(v, false)] (nnfToTokens H)⟩] ++
        heavyBranchPass^[vs.length] [⟨vs, vL, restrictNnfToks [(v, true)] (nnfToTokens H)⟩] := by
      rw [Function.iterate_succ_apply,
        iterate_flatMap_eq heavyBranchPass heavyBranchStep (fun _ => rfl)]
      simp [heavyBranchPass, heavyBranchStep]
    obtain ⟨ht0, hcf0, hsz0, hd0, hv0, _⟩ := restrictNnfToks_single_cons_spec hvlt false H hvars
    obtain ⟨ht1, hcf1, hsz1, hd1, hv1, _⟩ := restrictNnfToks_single_cons_spec hvlt true H hvars
    obtain ⟨hl0, hm0, hs0⟩ := ih vL _ hcf0 hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hv0
    obtain ⟨hl1, hm1, hs1⟩ := ih vL _ hcf1 hnd.2 (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hv1
    simp only [List.length_cons, hstep, ht0, ht1]
    refine ⟨by rw [List.length_append, hl0, hl1, pow_succ]; omega, fun q hq => ?_, ?_⟩
    · rcases List.mem_append.1 hq with hq0 | hq1
      · obtain ⟨a, b, H', h1, h2, h3, h4, h5⟩ := hm0 q hq0
        exact ⟨a, b, H', h1, h2, h3.trans hsz0, fun i => (h4 i).trans (hd0 i), h5⟩
      · obtain ⟨a, b, H', h1, h2, h3, h4, h5⟩ := hm1 q hq1
        exact ⟨a, b, H', h1, h2, h3.trans hsz1, fun i => (h4 i).trans (hd1 i), h5⟩
    · rw [List.map_append, List.sum_append, hs0, hs1]
      simp only [List.cons_append, satCountOnVars, ht0, ht1]

/-- First-key lookup is invariant under `List.reverse` when the keys are duplicate-free. -/
private theorem find?_reverse_of_nodup_fst {l : List (ℕ × Bool)} (hnd : (l.map Prod.fst).Nodup)
    (u : ℕ) :
    l.reverse.find? (fun p => decide (p.1 = u)) = l.find? (fun p => decide (p.1 = u)) := by
  by_cases hu : ∃ p ∈ l, p.1 = u
  · obtain ⟨p, hp, rfl⟩ := hu
    have hnd_rev : (l.reverse.map Prod.fst).Nodup := by
      rw [List.map_reverse]
      exact List.nodup_reverse.2 hnd
    rw [List.find?_eq_some_of_nodup_map hnd_rev (List.mem_reverse.2 hp),
      List.find?_eq_some_of_nodup_map hnd hp]
  · rw [List.find?_eq_none.2 fun p hp => mt of_decide_eq_true fun h =>
          hu ⟨p, List.mem_reverse.1 hp, h⟩,
      List.find?_eq_none.2 fun p hp => mt of_decide_eq_true fun h => hu ⟨p, hp, h⟩]

private theorem fixBranchPass_spec (mt : List MacroTok) (J : List ℕ) :
    ∀ (fv : List ℕ) (acc : List (ℕ × Bool)),
      let out := fixBranchPass^[fv.length] [⟨mt, J, fv, acc⟩]
      out.length = 2 ^ fv.length ∧
      (∀ q ∈ out, ∃ z : BitString fv.length,
        q = ⟨mt, J, [], (assocOfFixList fv (List.ofFn z)).reverse ++ acc⟩) ∧
      ∀ F : List (ℕ × Bool) → ℕ,
        (out.map fun q => F q.rho).sum =
          ∑ z : BitString fv.length, F ((assocOfFixList fv (List.ofFn z)).reverse ++ acc) := by
  intro fv
  induction fv with
  | nil =>
    intro acc
    refine ⟨rfl, fun q hq => ?_, fun F => by simp [assocOfFixList]⟩
    simp only [List.length_nil, Function.iterate_zero, id_eq, List.mem_singleton] at hq
    subst hq
    exact ⟨Fin.elim0, by simp [assocOfFixList]⟩
  | cons v vs ih =>
    intro acc
    have hstep_iter : fixBranchPass^[vs.length + 1] [⟨mt, J, v :: vs, acc⟩] =
        fixBranchPass^[vs.length] [⟨mt, J, vs, (v, false) :: acc⟩] ++
        fixBranchPass^[vs.length] [⟨mt, J, vs, (v, true) :: acc⟩] := by
      rw [Function.iterate_succ_apply,
        iterate_flatMap_eq fixBranchPass fixBranchStep (fun _ => rfl)]
      simp [fixBranchPass, fixBranchStep]
    have hcons_eq : ∀ (b : Bool) (w : BitString vs.length),
        (assocOfFixList (v :: vs) (List.ofFn (Fin.cons b w))).reverse ++ acc =
          (assocOfFixList vs (List.ofFn w)).reverse ++ (v, b) :: acc := fun b w => by
      simp only [assocOfFixList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.zip_cons_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append]
    obtain ⟨hl0, hm0, hs0⟩ := ih ((v, false) :: acc)
    obtain ⟨hl1, hm1, hs1⟩ := ih ((v, true) :: acc)
    simp only [List.length_cons, hstep_iter]
    refine ⟨by rw [List.length_append, hl0, hl1, pow_succ]; omega, fun q hq => ?_, fun F => ?_⟩
    · rcases List.mem_append.1 hq with hq0 | hq1
      · obtain ⟨w, rfl⟩ := hm0 q hq0
        exact ⟨Fin.cons false w, by rw [hcons_eq]⟩
      · obtain ⟨w, rfl⟩ := hm1 q hq1
        exact ⟨Fin.cons true w, by rw [hcons_eq]⟩
    · rw [List.map_append, List.sum_append, hs0 F, hs1 F,
        ← (Fin.consEquiv fun _ : Fin (vs.length + 1) => Bool).sum_comp,
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      simp_rw [Fin.consEquiv_apply, hcons_eq]

/-- Reversing a duplicate-free assignment association list preserves `reassembleMacroTree`. -/
private theorem reassembleMacroTree_reverse_assoc {v : ℕ} (table : List MinNnfEntry)
    {fv : List ℕ} (hnd : fv.Nodup) (z : BitString fv.length) (mt : List MacroTok) :
    reassembleMacroTree v table (assocOfFixList fv (List.ofFn z)).reverse mt =
      reassembleMacroTree v table (assocOfFixList fv (List.ofFn z)) mt := by
  have hfst : ((assocOfFixList fv (List.ofFn z)).map Prod.fst).Nodup := by
    have heq : (assocOfFixList fv (List.ofFn z)).map Prod.fst = fv := by
      unfold assocOfFixList; rw [List.map_fst_zip (by simp)]
    rwa [heq]
  have hfind := find?_reverse_of_nodup_fst hfst
  have hrest : ∀ toks, restrictNnfToks (assocOfFixList fv (List.ofFn z)).reverse toks =
      restrictNnfToks (assocOfFixList fv (List.ofFn z)) toks := fun toks => by
    unfold restrictNnfToks
    congr 1; refine List.map_congr_left fun t _ => by simp only [substTok, hfind]
  unfold reassembleMacroTree; congr 1
  refine List.flatMap_congr fun tok _ => by unfold reassembleMacroTok; split_ifs <;> simp [hrest]

/-- Every surviving variable of `reassembleMacroTree` on `nnfDecomp k H` under `fv`-assignment `z`
belongs to `J` (when `J, fv` partition `vL`). -/
private theorem reassembleMacroTree_vars_in_J {n k : ℕ} (hk : 1 ≤ k)
    (H Hz : DMFormula n) (vL J fv : List ℕ)
    (hH_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vL)
    (hor : ∀ u, u ∈ J ∨ u ∈ fv ↔ u ∈ vL) (z : BitString fv.length)
    (hHz_vars : ∀ i : Fin n, Hz.occ i ≠ 0 →
      partialOfFixList n fv z i = none ∧ ∃ G ∈ (nnfDecomp k H).leaves, G.occ i ≠ 0) :
    ∀ i : Fin n, Hz.occ i ≠ 0 → i.val ∈ J := by
  intro i hi
  obtain ⟨hnone, G, hG, hGi⟩ := hHz_vars i hi
  have hnot_fv : i.val ∉ fv := fun hmem => by simp [partialOfFixList, hmem] at hnone
  have hsum_pos : 0 < ((nnfDecomp k H).leaves.map (DMFormula.occ i)).sum :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hGi) (List.le_sum_of_mem (List.mem_map.2 ⟨G, hG, rfl⟩))
  have hMvar := (nnfDecomp_spec hk H).2.2.2 i
  exact ((hor i.val).2 (hH_vars i (by omega))).resolve_right hnot_fv

/-- Exact `#SAT` preservation across one macro-tree restriction/reassembly step over `fixVars`. -/
private theorem sum_satCountOnVars_reassemble {n k cap : ℕ} (hk : 1 ≤ k)
    (hcap : (2 * (2 * k) + 5) ^ (2 * (2 * k) + 1) ≤ cap)
    (H : DMFormula n) (vL J fv : List ℕ)
    (hvL_nd : vL.Nodup) (hvL_lt : ∀ u ∈ vL, u < n)
    (hH_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ vL)
    (hJ_nd : J.Nodup) (hfv_nd : fv.Nodup) (hdisj : ∀ u, u ∈ J → u ∉ fv)
    (hor : ∀ u, u ∈ J ∨ u ∈ fv ↔ u ∈ vL) :
    ∑ z : BitString fv.length,
        satCountOnVars J
          (reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
            (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H))) =
      satCountOnVars vL (nnfToTokens H) := by
  classical
  obtain ⟨hMsz, hMev, _, _⟩ := nnfDecomp_spec hk H
  have hJ_lt : ∀ u ∈ J, u < n := fun u hu => hvL_lt u ((hor u).1 (Or.inl hu))
  have hfv_lt : ∀ u ∈ fv, u < n := fun u hu => hvL_lt u ((hor u).1 (Or.inr hu))
  have hlen_sum : J.length + fv.length = vL.length := by
    have hnd_app : (J ++ fv).Nodup := List.nodup_append.2 ⟨hJ_nd, hfv_nd, fun a ha b hb heq =>
      hdisj a ha (heq ▸ hb)⟩
    simpa [List.length_append] using ((List.perm_ext_iff_of_nodup hnd_app hvL_nd).2 fun u => by
      simp only [List.mem_append, hor]).length_eq
  have hvL_le_n : vL.length ≤ n :=
    (card_decodeFinEquiv (e := Equiv.refl (Fin n)) hvL_nd hvL_lt).symm.trans_le
      ((card_le_univ _).trans_eq (Fintype.card_fin n))
  let proj : BitString n → BitString fv.length := fun x j =>
    x ⟨fv[j.val], hfv_lt _ (List.getElem_mem j.isLt)⟩
  let fvSet := decodeFinEquiv (Equiv.refl (Fin n)) fv
  have hterm : ∀ z : BitString fv.length,
      2 ^ (n - J.length) *
        satCountOnVars J
          (reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
            (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H))) =
        2 ^ fv.length * #{x : BitString n | H.eval x = true ∧ proj x = z} := fun z => by
    obtain ⟨Hz, hHz_tok, hHz_ev, _, _, hHz_vars⟩ := reassembleMacroTree_spec hcap
      (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z)) (find?_assocOfFixList z)
      (nnfDecomp k H) hMsz
    rw [hHz_tok, two_pow_mul_satCountOnVars J Hz hJ_nd hJ_lt
      (reassembleMacroTree_vars_in_J hk H Hz vL J fv hH_vars hor z hHz_vars)]
    have hHz_eq : ∀ x : BitString n, Hz.eval x = H.eval ((partialOfFixList n fv z).fill x) :=
      fun x => (hHz_ev x).trans (hMev _)
    let fillFn : BitString n → BitString n := (partialOfFixList n fv z).fill
    rw [Finset.card_eq_sum_card_fiberwise (f := fillFn)
        (t := Finset.univ.filter fun y : BitString n => H.eval y = true ∧ proj y = z) fun x hx => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hHz_eq] at hx ⊢
          refine ⟨hx, funext fun j => ?_⟩
          simp only [proj, fillFn, PartialAssignment.fill, partialOfFixList,
            List.getElem_mem j.isLt, ↓reduceDIte, Option.getD_some,
            hfv_nd.idxOf_getElem j.val j.isLt]]
    have hfib : ∀ y ∈ Finset.univ.filter (fun y : BitString n => H.eval y = true ∧ proj y = z),
        ((Finset.univ.filter fun x : BitString n => Hz.eval x = true).filter
          fun x => fillFn x = y).card = 2 ^ fv.length := fun y hy => by
      have hy' := (Finset.mem_filter.1 hy).2
      have hf : (Finset.univ.filter fun x : BitString n => Hz.eval x = true).filter
            (fun x => fillFn x = y) =
          Finset.univ.filter fun x : BitString n => ∀ i ∉ fvSet, x i = y i := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hHz_eq, fvSet, mem_decodeFinEquiv,
          Equiv.refl_apply]
        refine ⟨fun ⟨_, hxy⟩ i him => ?_, fun hx => ?_⟩
        · rw [← hxy]
          simp [fillFn, partialOfFixList, him]
        · have hfeq : fillFn x = y := funext fun i => by
            by_cases him : i.val ∈ fv
            · simp only [fillFn, PartialAssignment.fill, partialOfFixList, him, ↓reduceDIte,
                Option.getD_some]
              have hidx := List.idxOf_lt_length_of_mem him
              simpa only [proj,
                show (⟨fv[fv.idxOf i.val]'hidx, hfv_lt _ (List.getElem_mem hidx)⟩ : Fin n) = i from
                  Fin.ext (List.getElem_idxOf hidx)] using (congrFun hy'.2 ⟨_, hidx⟩).symm
            · simp [fillFn, partialOfFixList, him, hx i him]
          exact ⟨by change H.eval (fillFn x) = true; rw [hfeq]; exact hy'.1, hfeq⟩
      rw [hf, card_filter_forall_notMem_eq, card_decodeFinEquiv hfv_nd hfv_lt]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum_eq :
      2 ^ (n - J.length) *
        ∑ z : BitString fv.length,
          satCountOnVars J
            (reassembleMacroTree (2 * k) (buildMinNnfTable (2 * k) cap)
              (assocOfFixList fv (List.ofFn z)) (macroTreeToTokens (nnfDecomp k H))) =
        2 ^ fv.length * #{x : BitString n | H.eval x = true} := by
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => congrArg Finset.card (by ext x; simp)
  rw [show 2 ^ (n - J.length) = 2 ^ fv.length * 2 ^ (n - vL.length) by
      rw [← pow_add]
      congr 1
      omega,
    Nat.mul_assoc, ← two_pow_mul_satCountOnVars vL H hvL_nd hvL_lt hH_vars] at hsum_eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hsum_eq)

private theorem length_nnfToTokens_le_two_mul_add_one {n : ℕ} {H : DMFormula n}
    (hcf : H.IsConstOrNoConst) : (nnfToTokens H).length ≤ 2 * H.leafSize + 1 := by
  rcases hcf with ⟨c, rfl⟩ | hcf'
  · cases c <;> simp [nnfToTokens]
  · have := length_nnfToTokens_of_noConst hcf'
    omega

private theorem two_pow_eShrink_bounds {q a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) :
    (1 / 2 : ℝ) * (2 ^ a : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤
      (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) ∧
    (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) ≤
      (2 ^ a : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) := by
  have hsub : a / (2 * q) + 1 ≤ 2 * a := by
    have : a / (2 * q) ≤ a / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hdiv_le : ((a / (2 * q) : ℕ) : ℝ) ≤ (a : ℝ) / (2 * q : ℝ) :=
    (le_div_iff₀ (by positivity)).2 (by exact_mod_cast Nat.div_mul_le_self a (2 * q))
  have hdiv_ge : (a : ℝ) / (2 * q : ℝ) ≤ ((a / (2 * q) + 1 : ℕ) : ℝ) :=
    (div_le_iff₀ (by positivity)).2
      (by cast_linarith [Nat.lt_mul_div_succ a (by omega : 0 < 2 * q)])
  have hlin : (a : ℝ) * ((2 : ℝ) - 1 / (2 * q : ℝ)) = 2 * (a : ℝ) - (a : ℝ) / (2 * q : ℝ) := by
    ring
  have hcast_e : ((2 * a - (a / (2 * q) + 1) : ℕ) : ℝ) =
      2 * (a : ℝ) - (((a / (2 * q) : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  push_cast at hdiv_ge
  refine ⟨?_, ?_⟩
  · calc (1 / 2 : ℝ) * (2 ^ a : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
        = (2 : ℝ) ^ ((a : ℝ) * ((2 : ℝ) - 1 / (2 * q : ℝ)) - 1) := by
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), one_div,
            ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num)]
          congr 1
          ring
      _ ≤ (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
            (Real.rpow_natCast _ _)
  · rw [← Real.rpow_natCast 2, ← Real.rpow_natCast 2 a, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private theorem one_le_of_hastad_bound {q C_nat n : ℕ} (hn : 1 ≤ n)
    (hC : ∀ G : DMFormula n,
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3) :
    1 ≤ C_nat := by
  by_contra h0
  have hC0 : C_nat = 0 := by omega
  subst hC0
  set p : ℝ := 1 / (2 ^ talA n : ℝ)
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.one_le_two_pow)
  set c : ℝ := p ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hp0 _
  have hex : ∀ k : ℕ, ∃ G : DMFormula n, G.leafSize = k := fun k => by
    induction k with
    | zero => exact ⟨.const false, rfl⟩
    | succ k ih =>
      obtain ⟨G, hG⟩ := ih
      exact ⟨.and (.lit ⟨0, hn⟩ false) G, by simp [hG, Nat.add_comm]⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / c)
  obtain ⟨G, hG⟩ := hex k
  have h1 := hC G
  have hnn : 0 ≤ ∑ ρ : PartialAssignment (Fin n),
      rpWeight p ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) :=
    Finset.sum_nonneg fun ρ _ => mul_nonneg (rpWeight_nonneg hp0.le hp1 ρ) (Nat.cast_nonneg _)
  have hck : 6 < c * (k : ℝ) := by rwa [div_lt_iff₀ hc_pos, mul_comm] at hk
  simp only [Nat.cast_zero, zero_div, zero_sub, hG] at h1
  linarith

private theorem nnfDecomp_leaves_sum_leafSize_le {n k : ℕ} (hk : 1 ≤ k) (H : DMFormula n) :
    ((nnfDecomp k H).leaves.map DMFormula.leafSize).sum ≤ 2 * H.leafSize := by
  calc ((nnfDecomp k H).leaves.map DMFormula.leafSize).sum
      = ((nnfDecomp k H).leaves.map fun G => ∑ i : Fin n, G.occ i).sum := by
          simp only [DMFormula.sum_occ_eq_leafSize]
    _ = ∑ i : Fin n, ((nnfDecomp k H).leaves.map (DMFormula.occ i)).sum :=
          (Finset.sum_list_sum_comm Finset.univ (nnfDecomp k H).leaves DMFormula.occ).symm
    _ ≤ ∑ i : Fin n, 2 * H.occ i := Finset.sum_le_sum fun i _ => (nnfDecomp_spec hk H).2.2.2 i
    _ = 2 * H.leafSize := by rw [← Finset.mul_sum, DMFormula.sum_occ_eq_leafSize]

/-- Expected post-restriction formula size across `nnfDecomp (talK n) H'` is strictly less than
`bX / 2` under Håstad shrinkage `hC` and the bound `9 / talK n ≤ p ^ (2 - 1 / (2 * q))`. -/
private theorem nnfDecomp_expect_formulaSize_lt {q C_nat n lCur : ℕ} (hq : 1 ≤ q) (hC1 : 1 ≤ C_nat)
    (hC : ∀ (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    {H' : DMFormula n} (hH'L : H'.leafSize ≤ lCur) :
    let a := talA n
    let eShrink := 2 * a - (a / (2 * q) + 1)
    let bX := (3 * C_nat * lCur) / 2 ^ eShrink + 16
    2 * ((nnfDecomp (talK n) H').leaves.map fun G =>
          ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum <
      (bX : ℝ) := by
  classical
  intro a eShrink bX
  have hk1 : 1 ≤ talK n := le_max_left _ _
  have ha1 : 1 ≤ a := le_max_left _ _
  set M := nnfDecomp (talK n) H'
  set p_pow : ℝ := (1 / (2 ^ a : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
  have hsum_leaf : (M.leaves.map DMFormula.leafSize).sum ≤ 2 * lCur :=
    (nnfDecomp_leaves_sum_leafSize_le hk1 H').trans (Nat.mul_le_mul_left 2 hH'L)
  have hsum_le : (M.leaves.map fun G => ∑ ρ : PartialAssignment (Fin n),
        rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum ≤
      ((C_nat : ℝ) / 2 - 1 / 2) * p_pow * (2 * (lCur : ℝ)) + 3 * (M.leaves.length : ℝ) := by
    calc (M.leaves.map fun G => ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ a : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ)).sum
        ≤ (M.leaves.map fun G => ((C_nat : ℝ) / 2 - 1 / 2) * p_pow * (G.leafSize : ℝ) + 3).sum :=
            List.Forall₂.sum_le_sum (List.forall₂_iff_get.2 ⟨by simp, fun i h1 _ => by
              simpa using hC (M.leaves[i]'(by simpa using h1))⟩)
      _ = ((C_nat : ℝ) / 2 - 1 / 2) * p_pow * ((M.leaves.map DMFormula.leafSize).sum : ℝ) +
            3 * (M.leaves.length : ℝ) := by
            rw [List.sum_map_add, Nat.cast_list_sum, List.map_map, List.sum_map_mul_left,
              List.map_const', List.sum_replicate, nsmul_eq_mul]
            simp only [Function.comp_def]
            ring
      _ ≤ ((C_nat : ℝ) / 2 - 1 / 2) * p_pow * (2 * (lCur : ℝ)) + 3 * (M.leaves.length : ℝ) := by
            gcongr
            · exact mul_nonneg (by cast_linarith) (Real.rpow_nonneg (by positivity) _)
            · exact_mod_cast hsum_leaf
  have hK_r : 3 * (M.leaves.length : ℝ) ≤ p_pow * (lCur : ℝ) + 3 := by
    have hKr : (talK n : ℝ) * (M.leaves.length : ℝ) ≤ 3 * (lCur : ℝ) + (talK n : ℝ) := by
      exact_mod_cast (nnfDecomp_spec hk1 H').2.2.1.trans (by omega)
    have h9 : 3 * (M.leaves.length : ℝ) ≤ 9 / (talK n : ℝ) * (lCur : ℝ) + 3 := by
      rw [show 9 / (talK n : ℝ) * (lCur : ℝ) + 3 =
        (9 * (lCur : ℝ) + 3 * (talK n : ℝ)) / (talK n : ℝ) by field_simp]
      exact (le_div_iff₀ (by positivity)).2 (by linarith)
    exact h9.trans (by gcongr)
  have hdiv_lt : (3 * C_nat * lCur : ℝ) / (2 ^ eShrink : ℝ) <
      ((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) + 1 :=
    (div_lt_iff₀ (by positivity)).2 <| by
      cast_linarith [Nat.lt_mul_div_succ (3 * C_nat * lCur) (Nat.two_pow_pos eShrink)]
  have hp_inv : p_pow ≤ 1 / (2 ^ eShrink : ℝ) := by
    dsimp only [p_pow]
    rw [one_div (2 ^ a : ℝ), Real.inv_rpow (by positivity), one_div (2 ^ eShrink : ℝ)]
    exact inv_anti₀ (by positivity) (two_pow_eShrink_bounds hq ha1).2
  have hp_mul : 2 * ((C_nat : ℝ) * p_pow * (lCur : ℝ)) ≤
      (3 * C_nat * lCur : ℝ) / (2 ^ eShrink : ℝ) :=
    calc 2 * ((C_nat : ℝ) * p_pow * (lCur : ℝ))
        ≤ 3 * (C_nat : ℝ) * (1 / (2 ^ eShrink : ℝ)) * (lCur : ℝ) := by
          have : 0 ≤ (C_nat : ℝ) * p_pow * (lCur : ℝ) := by positivity
          calc 2 * ((C_nat : ℝ) * p_pow * (lCur : ℝ))
              ≤ 3 * (C_nat : ℝ) * p_pow * (lCur : ℝ) := by linarith
            _ ≤ 3 * (C_nat : ℝ) * (1 / (2 ^ eShrink : ℝ)) * (lCur : ℝ) := by gcongr
      _ = (3 * C_nat * lCur : ℝ) / (2 ^ eShrink : ℝ) := by ring
  have hbX_cast : (bX : ℝ) = ((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) + 16 := by
    dsimp only [bX]; push_cast; rfl
  linarith

private theorem card_bad_zero_of_deg_mul_leaf_zero {n k dMax lCur : ℕ} (hk : 1 ≤ k)
    {H' : DMFormula n} {vL fv : List ℕ}
    (hvL_lt : ∀ u ∈ vL, u < n) (hH'L : H'.leafSize ≤ lCur)
    (hH'vars : ∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ vL)
    (hH'deg : ∀ j : Fin vL.length, H'.occ ⟨vL[j.val], hvL_lt _ (List.getElem_mem j.isLt)⟩ ≤ dMax)
    (hzero : dMax * lCur = 0) (lNext : ℕ) :
    #{z : BitString fv.length |
      lNext < ((nnfDecomp k H').leaves.map fun G =>
        Boolean.formulaSize (G.eval ∘ (partialOfFixList n fv z).fill)).sum} = 0 := by
  have hH'0 : H'.leafSize = 0 := by
    rcases Nat.mul_eq_zero.1 hzero with hd0 | hl0
    · rw [← DMFormula.sum_occ_eq_leafSize]
      refine Finset.sum_eq_zero fun i _ => by_contra fun hne => ?_
      have hidx := List.idxOf_lt_length_of_mem (hH'vars i hne)
      have hj := hH'deg ⟨vL.idxOf i.val, hidx⟩
      rw [show (⟨vL[vL.idxOf i.val]'hidx, hvL_lt _ (List.getElem_mem hidx)⟩ : Fin n) = i from
        Fin.ext (List.getElem_idxOf hidx), hd0] at hj
      omega
    · omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _
  have hsum0 : ((nnfDecomp k H').leaves.map fun G =>
      Boolean.formulaSize (G.eval ∘ (partialOfFixList n fv z).fill)).sum = 0 := by
    refine List.sum_eq_zero_iff.2 fun x hx => ?_
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hx
    have hG0 : G.leafSize = 0 := Nat.le_zero.1 <|
      (List.le_sum_of_mem (List.mem_map.2 ⟨G, hG, rfl⟩)).trans
        ((nnfDecomp_leaves_sum_leafSize_le hk H').trans (by omega))
    exact Nat.le_zero.1 <|
      (formulaSize_comp_fill_le G.eval _).trans ((formulaSize_eval_le_dm G).trans hG0.le)
  rw [hsum0]
  omega

/-- Semantic specification of the light-node macro-tree fix-and-reassemble stage
(`decompAndChoose`, `fixBranchPass^[fCnt]`, and `reassembleMacroTree`). -/
private theorem decompAndChoose_fixBranch_reassemble_spec {q C_nat n n' lCur dMax : ℕ}
    (hq : 1 ≤ q) (hC1 : 1 ≤ C_nat)
    (hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64)
    (hC : ∀ G : DMFormula n,
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    (hbinom : Real.exp (-((n' : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤ 1 / 4)
    {vL : List ℕ} (hvL_len : vL.length = n') (hvL_nd : vL.Nodup) (hvL_lt : ∀ u ∈ vL, u < n)
    {ln : FormulaNode} {H' : DMFormula n}
    (hln1 : ln.vars = vL) (hH'tok : ln.toks = nnfToTokens H') (hH'L : H'.leafSize ≤ lCur)
    (hH'vars : ∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ vL)
    (hH'deg : ∀ j : Fin vL.length, H'.occ ⟨vL[j.val], hvL_lt _ (List.getElem_mem j.isLt)⟩ ≤ dMax) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let a := talA n
    let mLo := n' / (2 * 2 ^ a)
    let fCnt := n' - mLo
    let bX := roundBX q C_nat ⟨⟨n, table⟩, n', lCur⟩
    let lNext := 2 * bX
    let out := (fixBranchPass^[fCnt] [decompAndChoose n table bX mLo ln]).map fun p =>
      (⟨p.freeVars, reassembleMacroTree (2 * talK n) table p.rho p.macroToks⟩ : FormulaNode)
    out.length = 2 ^ fCnt ∧
    (∀ q ∈ out, q.vars.length = mLo ∧
      (leafCountToks q.toks ≤ lNext → GoodNodeInv n mLo lNext q)) ∧
    (out.map fun p => satCountOnVars p.vars p.toks).sum = satCountOnVars ln.vars ln.toks ∧
    ((out.filter fun p => decide (lNext < leafCountToks p.toks)).length : ℝ) ≤
      (2 ^ fCnt : ℝ) *
        (if dMax * lCur = 0 then 0
         else Real.exp (-(2 * (bX : ℝ) ^ 2 /
           ((2 * (talK n : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) := by
  classical
  intro table a mLo fCnt bX lNext out
  have hk1 : 1 ≤ talK n := le_max_left _ _
  set M := nnfDecomp (talK n) H'
  obtain ⟨hJ_len, hfv_len, hJ_nd, hfv_nd, hJ_disj, hJ_or, hmc⟩ :=
    chooseFreeSet_spec (n := n) (k := talK n) (cap := n + 64) (a := a)
      (dMax := dMax) (L_cur := lCur) (B_X := bX) (mLo := mLo) hk1 hcap
      vL hvL_nd hvL_lt (by rw [hvL_len]) H' hH'L hH'vars hH'deg
      (nnfDecomp_expect_formulaSize_lt hq hC1 hC h9k hH'L) (by rw [hvL_len]; exact hbinom)
  set res := chooseFreeSet (2 * talK n) table a bX mLo vL (macroLeafComps (macroTreeToTokens M))
  set J := res.1
  set fv := res.2
  have hfv_fCnt : fv.length = fCnt := by rw [hfv_len, hvL_len]
  have hdec_eq : decompAndChoose n table bX mLo ln = ⟨macroTreeToTokens M, J, fv, []⟩ := by
    simp only [decompAndChoose, hln1, hH'tok, macroTreeDecompToks_eq hk1 H', res, J, fv, M, a]
  obtain ⟨hfb_len, hfb_mem, hfb_sum⟩ := fixBranchPass_spec (macroTreeToTokens M) J fv []
  have hrev_z : ∀ z : BitString fv.length,
      reassembleMacroTree (2 * talK n) table ((assocOfFixList fv (List.ofFn z)).reverse ++ [])
        (macroTreeToTokens M) =
      reassembleMacroTree (2 * talK n) table (assocOfFixList fv (List.ofFn z))
        (macroTreeToTokens M) := fun z => by
    rw [List.append_nil, reassembleMacroTree_reverse_assoc table hfv_nd z]
  refine ⟨by dsimp only [out]; rw [hdec_eq, List.length_map, ← hfv_fCnt]; exact hfb_len, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hq
    rw [hdec_eq, ← hfv_fCnt] at hfn
    obtain ⟨z, rfl⟩ := hfb_mem fn hfn
    refine ⟨hJ_len, fun hlc => ?_⟩
    rw [hrev_z z] at hlc ⊢
    obtain ⟨Hz, hHz_tok, _, _, hHz_cf, hHz_vars⟩ := reassembleMacroTree_spec hcap
      (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z))
      (find?_assocOfFixList z) M (nnfDecomp_spec hk1 H').1
    rw [hHz_tok, leafCountToks_nnfToTokens] at hlc
    exact ⟨Hz, hHz_tok, hHz_cf, hlc, hJ_len, hJ_nd,
      fun u hu => hvL_lt u ((hJ_or u).1 (Or.inl hu)),
      reassembleMacroTree_vars_in_J hk1 H' Hz vL J fv hH'vars hJ_or z hHz_vars⟩
  · dsimp only [out]
    rw [hdec_eq, List.map_map, ← hfv_fCnt,
      List.map_congr_left (g := fun p : FixNode =>
        satCountOnVars J (reassembleMacroTree (2 * talK n) table p.rho (macroTreeToTokens M)))
        fun p hp => by obtain ⟨z, rfl⟩ := hfb_mem p hp; rfl,
      hfb_sum (fun acc =>
        satCountOnVars J (reassembleMacroTree (2 * talK n) table acc (macroTreeToTokens M))),
      Finset.sum_congr rfl fun z _ => by rw [hrev_z z], hln1, hH'tok]
    exact sum_satCountOnVars_reassemble hk1 hcap H' vL J fv hvL_nd hvL_lt hH'vars hJ_nd
      hfv_nd hJ_disj hJ_or
  · dsimp only [out]
    rw [hdec_eq, ← hfv_fCnt, List.length_filter_eq_sum, List.map_map,
      List.map_congr_left (g := fun p : FixNode =>
        if lNext < leafCountToks
          (reassembleMacroTree (2 * talK n) table p.rho (macroTreeToTokens M))
        then 1 else 0) fun p hp => by
          obtain ⟨z, rfl⟩ := hfb_mem p hp
          simp only [Function.comp_apply, decide_eq_true_eq],
      hfb_sum fun acc => if lNext < leafCountToks
        (reassembleMacroTree (2 * talK n) table acc (macroTreeToTokens M)) then 1 else 0]
    have hrev_bad : ∑ z : BitString fv.length,
        (if lNext < leafCountToks (reassembleMacroTree (2 * talK n) table
          ((assocOfFixList fv (List.ofFn z)).reverse ++ []) (macroTreeToTokens M)) then 1 else 0) ≤
        #{z : BitString fv.length |
          lNext < (M.leaves.map fun G =>
            Boolean.formulaSize (G.eval ∘ (partialOfFixList n fv z).fill)).sum} := by
      rw [Finset.card_filter]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hrev_z z]
      obtain ⟨Hz, hHz_tok, _, hHz_le, _, _⟩ := reassembleMacroTree_spec hcap
        (partialOfFixList n fv z) (assocOfFixList fv (List.ofFn z))
        (find?_assocOfFixList z) M (nnfDecomp_spec hk1 H').1
      rw [hHz_tok, leafCountToks_nnfToTokens]
      split_ifs <;> omega
    refine (Nat.cast_le.2 hrev_bad).trans ?_
    split_ifs with hzero
    · rw [card_bad_zero_of_deg_mul_leaf_zero hk1 hvL_lt hH'L hH'vars hH'deg hzero lNext]
      simp
    · have hmc' := hmc lNext (by dsimp [lNext]; omega)
      rw [show (lNext : ℝ) - (bX : ℝ) = (bX : ℝ) by dsimp only [lNext]; push_cast; ring] at hmc'
      exact hmc'.trans_eq (by rw [hfv_fCnt])

/-- Semantic specification of Stage A (`heavyStage`): branching on `nCur / 10` heavy variables
multiplies active nodes by `2 ^ (nCur / 10)`, preserves total `#SAT`, and bounds remaining
variable degrees by `10 * lCur / nCur`. -/
private theorem heavyStage_spec {n nCur lCur : ℕ} {goodNodes : List FormulaNode}
    (hgood : ∀ nd ∈ goodNodes, GoodNodeInv n nCur lCur nd) :
    let hCnt := nCur / 10
    let n' := nCur - hCnt
    let dMax := 10 * lCur / nCur
    let lightNodes := heavyStage ⟨hCnt, dMax, goodNodes⟩
    lightNodes.length = goodNodes.length * 2 ^ hCnt ∧
    (∀ ln ∈ lightNodes, ∃ (H' : DMFormula n) (hlt' : ∀ u ∈ ln.vars, u < n),
      ln.vars.length = n' ∧ ln.vars.Nodup ∧ ln.toks = nnfToTokens H' ∧
      H'.leafSize ≤ lCur ∧ (∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ ln.vars) ∧
      ∀ j : Fin ln.vars.length,
        H'.occ ⟨ln.vars[j.val], hlt' _ (List.getElem_mem j.isLt)⟩ ≤ dMax) ∧
    (lightNodes.map fun p => satCountOnVars p.vars p.toks).sum =
      (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum := by
  intro hCnt n' dMax lightNodes
  have hlight_eq : lightNodes = goodNodes.flatMap fun nd =>
      (heavyBranchPass^[hCnt] [splitHeavyNode hCnt dMax nd]).map fun p =>
        ⟨p.lightVars, p.toks⟩ := by
    dsimp only [lightNodes, heavyStage]
    rw [iterate_flatMap_eq heavyBranchPass heavyBranchStep (fun _ => rfl), List.flatMap_map,
      List.map_flatMap]
  have hnode : ∀ nd ∈ goodNodes,
      let lns := (heavyBranchPass^[hCnt] [splitHeavyNode hCnt dMax nd]).map fun p =>
        (⟨p.lightVars, p.toks⟩ : FormulaNode)
      lns.length = 2 ^ hCnt ∧
      (∀ ln ∈ lns, ∃ (H' : DMFormula n) (hlt' : ∀ u ∈ ln.vars, u < n), ln.vars.length = n' ∧
        ln.vars.Nodup ∧ ln.toks = nnfToTokens H' ∧ H'.leafSize ≤ lCur ∧
        (∀ i : Fin n, H'.occ i ≠ 0 → i.val ∈ ln.vars) ∧
        ∀ j : Fin ln.vars.length,
          H'.occ ⟨ln.vars[j.val], hlt' _ (List.getElem_mem j.isLt)⟩ ≤ dMax) ∧
      (lns.map fun p => satCountOnVars p.vars p.toks).sum = satCountOnVars nd.vars nd.toks := by
    intro nd hnd
    obtain ⟨hh_len, hvL_len, hh_nd, hvL_nd, hdisj, hor, hdeg_vL⟩ :=
      splitHeavyNode_spec (hgood nd hnd)
    obtain ⟨H, htok, hcf, hHL, hlen, hnd_v, hlt, hvars⟩ := hgood nd hnd
    set sp := splitHeavyNode hCnt dMax nd
    have hhv_nd := List.nodup_append.2 ⟨hh_nd, hvL_nd, fun u hu w hw h => hdisj u hu (h ▸ hw)⟩
    have hhv_lt : ∀ u ∈ sp.heavyVars ++ sp.lightVars, u < n :=
      fun u hu => hlt u ((hor u).1 (List.mem_append.1 hu))
    have hhv_vars : ∀ i : Fin n, H.occ i ≠ 0 → i.val ∈ sp.heavyVars ++ sp.lightVars :=
      fun i hi => List.mem_append.2 ((hor i.val).2 (hvars i hi))
    obtain ⟨hhb_len, hhb_mem, hhb_sum⟩ :=
      heavyBranchPass_spec sp.heavyVars sp.lightVars H hcf hhv_nd hhv_lt hhv_vars
    rw [show sp = ⟨sp.heavyVars, sp.lightVars, nnfToTokens H⟩ from htok ▸ rfl,
      show hCnt = sp.heavyVars.length from hh_len.symm]
    refine ⟨by rw [List.length_map, hhb_len], fun ln hln => ?_, ?_⟩
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hln
      obtain ⟨_, hq2, H', h1, _, h3, h4, h5⟩ := hhb_mem q hq'
      refine ⟨H', fun u hu => hlt u ((hor u).1 (Or.inr (hq2 ▸ hu))), hq2 ▸ hvL_len, hq2 ▸ hvL_nd,
        h1, h3.trans hHL, fun i hi => hq2 ▸ h5 i hi, fun j => ?_⟩
      have hjv : q.lightVars[j.val] ∈ sp.lightVars := hq2 ▸ List.getElem_mem j.isLt
      exact (h4 ⟨q.lightVars[j.val], hlt _ ((hor _).1 (Or.inr hjv))⟩).trans
        (varDegToks_nnfToTokens ⟨q.lightVars[j.val], _⟩ H ▸ htok ▸ hdeg_vL _ hjv)
    · rw [List.map_map]
      exact hhb_sum.trans (htok ▸ satCountOnVars_congr_set H hhv_nd hnd_v hhv_lt hlt
        ((List.length_append ..).trans (by omega)) hhv_vars hvars)
  refine ⟨hlight_eq ▸ List.length_flatMap_of_forall_length_eq fun nd hnd => (hnode nd hnd).1,
    fun ln hln => ?_, ?_⟩
  · obtain ⟨nd, hnd, hln'⟩ := List.mem_flatMap.1 (hlight_eq ▸ hln)
    exact (hnode nd hnd).2.1 ln hln'
  · rw [hlight_eq, List.sum_map_flatMap, List.map_congr_left fun nd hnd => (hnode nd hnd).2.2]

private theorem roundStopFlag_eq_false_iff {q : ℕ} {h : RoundHdr} :
    roundStopFlag q h = false ↔
      8 * 2 ^ talA h.env.n * talStop q h.env.n ≤ h.nCur ∧ 20 ≤ h.nCur := by
  simp only [roundStopFlag, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]

/-- Full single-round correctness, `GoodNodeInv` preservation, and bad-node tail bound for
`shrinkRound`. -/
theorem shrinkRound_spec {q C_nat n nCur lCur : ℕ} (hq : 1 ≤ q)
    (hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64)
    (hC : ∀ G : DMFormula n,
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)))
    (hactive : ¬(nCur < 8 * 2 ^ talA n * talStop q n ∨ nCur < 20))
    (hbinom : Real.exp (-(((nCur - nCur / 10 : ℕ) : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤
      1 / 4)
    (goodNodes : List FormulaNode) (badCount : ℕ)
    (hgood : ∀ node ∈ goodNodes, GoodNodeInv n nCur lCur node) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let st : RoundState := ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩
    let mLo := (nCur - nCur / 10) / (2 * 2 ^ talA n)
    let dMax := 10 * lCur / nCur
    let bX := roundBX q C_nat (roundHdr st)
    let lNext := 2 * bX
    let badNext := roundBadNext q C_nat st
    let st' := shrinkRound q C_nat st
    st'.env = ⟨n, table⟩ ∧ st'.nCur = mLo ∧ st'.lCur = lNext ∧
    st'.bad + (st'.good.map fun p => satCountOnVars p.vars p.toks).sum =
      badCount + (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum ∧
    (∀ node ∈ st'.good, GoodNodeInv n mLo lNext node) ∧
    st'.good.length ≤ goodNodes.length * 2 ^ (nCur - mLo) ∧
    (badNext.length : ℝ) ≤ (goodNodes.length : ℝ) * (2 ^ (nCur - mLo) : ℝ) *
      (if dMax * lCur = 0 then 0
       else Real.exp (-(2 * (bX : ℝ) ^ 2 /
         ((2 * (talK n : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) := by
  intro table st mLo dMax bX lNext badNext st'
  set hCnt := nCur / 10
  set n' := nCur - hCnt
  set fCnt := n' - mLo
  have hfl : roundStopFlag q (roundHdr st) = false := roundStopFlag_eq_false_iff.2
    ⟨(by omega : 8 * 2 ^ talA n * talStop q n ≤ nCur), (by omega : 20 ≤ nCur)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : goodNodes = [] := List.eq_nil_iff_forall_not_mem.2 fun nd hnd => by
      obtain ⟨_, _, _, _, hlen, _, hlt, _⟩ := hgood nd hnd
      cases hv : nd.vars with
      | nil => simp [hv] at hlen; omega
      | cons u _ => exact Nat.not_lt_zero u (hlt u (hv ▸ List.mem_cons_self ..))
    subst hnil
    have hreass0 : roundReassembled q C_nat st = [] := by
      dsimp only [roundReassembled, fixStage, heavyStage, st]
      rw [List.map_nil, iterate_flatMap_eq heavyBranchPass heavyBranchStep (fun _ => rfl),
        List.flatMap_nil, List.map_nil, List.map_nil,
        iterate_flatMap_eq fixBranchPass fixBranchStep (fun _ => rfl),
        List.flatMap_nil, List.map_nil]
    have hbf0 : bruteForceWeighted mLo [] = 0 := by rw [bruteForceWeighted_eq mLo [] (by simp)]; rfl
    simp [st', shrinkRound, shrinkRoundElse, badNext, roundBadNext, hfl, hreass0, hbf0,
      mLo, lNext, bX, st, table]
  have hC1 : 1 ≤ C_nat := one_le_of_hastad_bound hn hC
  set lightNodes := heavyStage ⟨hCnt, dMax, goodNodes⟩
  set reassembled := roundReassembled q C_nat st
  obtain ⟨hlight_len, hlight_mem, hlight_sum⟩ := heavyStage_spec hgood
  have hreass_eq : reassembled = lightNodes.flatMap fun ln =>
      (fixBranchPass^[fCnt] [decompAndChoose n table bX mLo ln]).map fun p =>
        ⟨p.freeVars, reassembleMacroTree (2 * talK n) table p.rho p.macroToks⟩ := by
    dsimp only [reassembled, roundReassembled, fixStage, lightNodes, hCnt, dMax, bX, mLo, fCnt, n',
      st, table]
    rw [iterate_flatMap_eq fixBranchPass fixBranchStep (fun _ => rfl), List.flatMap_map,
      List.map_flatMap]
  have hln_spec := fun ln (hln : ln ∈ lightNodes) =>
    let ⟨H', hlt', hlen', hnd', htok', hL', hvars', hdeg'⟩ := hlight_mem ln hln
    decompAndChoose_fixBranch_reassemble_spec hq hC1 hcap hC h9k hbinom hlen' hnd' hlt'
      rfl htok' hL' hvars' hdeg'
  have hpow_tot : 2 ^ hCnt * 2 ^ fCnt = 2 ^ (nCur - mLo) := by
    have : mLo ≤ n' := Nat.div_le_self _ _
    rw [← pow_add, show hCnt + fCnt = nCur - mLo by omega]
  have hbad_eq_flt :
      badNext = reassembled.filter fun p => decide (lNext < leafCountToks p.toks) := by
    simp only [badNext, roundBadNext, hfl, Bool.false_eq_true, ↓reduceIte, lNext, bX, reassembled]
  rw [show st' = ⟨⟨n, table⟩, mLo, lNext,
      reassembled.filter fun p => decide (leafCountToks p.toks ≤ lNext),
      badCount + bruteForceWeighted mLo (badNext.map fun p => ⟨p.vars, p.toks, 1⟩)⟩ by
    simp only [st', shrinkRound, shrinkRoundElse, hfl, Bool.false_eq_true, ↓reduceIte,
      hbad_eq_flt, mLo, lNext, bX, reassembled, st, table]]
  refine ⟨rfl, rfl, rfl, ?_, fun q hq' => ?_, ?_, ?_⟩
  · rw [bruteForceWeighted_eq mLo _ fun q hq' =>
        let ⟨p, hp, hpq⟩ := List.mem_map.1 hq'
        let ⟨ln, hln, hpln⟩ :=
          List.mem_flatMap.1 (hreass_eq ▸ (List.mem_filter.1 (hbad_eq_flt ▸ hp)).1)
        hpq ▸ ((hln_spec ln hln).2.1 p hpln).1]
    simp only [List.map_map, Function.comp_def, Nat.one_mul, hbad_eq_flt]
    have hreass_sum : (reassembled.map fun p => satCountOnVars p.vars p.toks).sum =
        (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum := by
      rw [hreass_eq, List.sum_map_flatMap]
      exact (congrArg List.sum (List.map_congr_left fun ln hln => (hln_spec ln hln).2.2.1)).trans
        hlight_sum
    have hsplit : ((reassembled.filter fun p => decide (leafCountToks p.toks ≤ lNext)).map
          fun p => satCountOnVars p.vars p.toks).sum +
        ((reassembled.filter fun p => decide (lNext < leafCountToks p.toks)).map
          fun p => satCountOnVars p.vars p.toks).sum =
        (reassembled.map fun p => satCountOnVars p.vars p.toks).sum := by
      rw [List.sum_map_filter, List.sum_map_filter, ← List.sum_map_add]
      exact congrArg List.sum <| List.map_congr_left fun p _ => by
        by_cases h : leafCountToks p.toks ≤ lNext
        · simp [h, show ¬(lNext < leafCountToks p.toks) by omega]
        · simp [h, show lNext < leafCountToks p.toks by omega]
    omega
  · obtain ⟨ln, hln, hqln⟩ := List.mem_flatMap.1 (hreass_eq ▸ (List.mem_filter.1 hq').1)
    exact (hln_spec ln hln).2.1 q hqln |>.2 (of_decide_eq_true (List.mem_filter.1 hq').2)
  · exact (List.length_filter_le _ _).trans_eq <|
      (hreass_eq ▸ List.length_flatMap_of_forall_length_eq fun ln hln => (hln_spec ln hln).1).trans
        (by rw [hlight_len, Nat.mul_assoc, hpow_tot])
  · rw [hbad_eq_flt, hreass_eq, List.filter_flatMap, List.length_flatMap, Nat.cast_list_sum,
      List.map_map]
    refine (List.sum_le_length_nsmul _ _ fun y hy =>
      let ⟨ln, hln, hly⟩ := List.mem_map.1 hy
      hly.symm.le.trans (hln_spec ln hln).2.2.2).trans_eq ?_
    rw [List.length_map, hlight_len, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc,
      mul_assoc (goodNodes.length : ℝ)]
    exact congrArg (· * _) (congrArg _ (by exact_mod_cast hpow_tot))

/-- Exact invariant for `k ≤ nT` passes of `branchWeightedPass` on unit-weighted `GoodNodeInv`
nodes. -/
private theorem branchWeightedPass_good_inv {n nT lT : ℕ} :
    ∀ k, k ≤ nT → ∀ L : List WeightedNode,
      (∀ q ∈ L, q.weight = 1 ∧ GoodNodeInv n nT lT ⟨q.vars, q.toks⟩) →
      (branchWeightedPass^[k] L).length = L.length * 2 ^ k ∧
      (∀ q ∈ branchWeightedPass^[k] L, q.weight = 1 ∧ GoodNodeInv n (nT - k) lT ⟨q.vars, q.toks⟩) ∧
      ((branchWeightedPass^[k] L).map fun q => satCountOnVars q.vars q.toks).sum =
        (L.map fun q => satCountOnVars q.vars q.toks).sum := by
  intro k
  induction k with
  | zero => intro _ L hL; exact ⟨by simp, by simpa using hL, by simp⟩
  | succ k ih =>
    intro hk L hL
    rw [Function.iterate_succ_apply']
    obtain ⟨hl, hall, hsum⟩ := ih (by omega) L hL
    have hstep1 : ∀ q ∈ branchWeightedPass^[k] L,
        (branchWeightedStep q).length = 2 ∧
        (∀ r ∈ branchWeightedStep q, r.weight = 1 ∧
          GoodNodeInv n (nT - (k + 1)) lT ⟨r.vars, r.toks⟩) ∧
        ((branchWeightedStep q).map fun r => satCountOnVars r.vars r.toks).sum =
          satCountOnVars q.vars q.toks := by
      intro q hq
      obtain ⟨hq2, H, htok, _, hHL, hlen, hnd, hlt, hvars⟩ := hall q hq
      dsimp only at htok hlen hnd hlt hvars
      cases hvs : q.vars with
      | nil => rw [hvs, List.length_nil] at hlen; omega
      | cons v vs =>
        rw [hvs, List.length_cons] at hlen
        rw [hvs, List.nodup_cons] at hnd
        have hvlt : v < n := hlt v (hvs ▸ List.mem_cons_self ..)
        have hbr : ∀ b : Bool, GoodNodeInv n (nT - (k + 1)) lT
            ⟨vs, restrictNnfToks [(v, b)] (nnfToTokens H)⟩ := fun b => by
          obtain ⟨htok', hcf', hsz', _, hv', _⟩ :=
            restrictNnfToks_single_cons_spec hvlt b H (hvs ▸ hvars)
          exact ⟨_, htok', hcf', hsz'.trans hHL, by dsimp only; omega, hnd.2,
            fun u hu => hlt u (hvs ▸ List.mem_cons_of_mem _ hu), hv'⟩
        refine ⟨by simp [branchWeightedStep, hvs], fun r hr => ?_, by
          simp only [branchWeightedStep, hvs, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero, satCountOnVars]⟩
        simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hq2, htok ▸ hbr false⟩
        · exact ⟨hq2, htok ▸ hbr true⟩
    refine ⟨?_, fun q hq => ?_, ?_⟩
    · change ((branchWeightedPass^[k] L).flatMap branchWeightedStep).length = _
      rw [List.length_flatMap_of_forall_length_eq fun q hq => (hstep1 q hq).1, hl, pow_succ]
      ring
    · obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
      exact (hstep1 r hr).2.1 q hqr
    · change (((branchWeightedPass^[k] L).flatMap branchWeightedStep).map
        fun q => satCountOnVars q.vars q.toks).sum = _
      rw [List.sum_map_flatMap, List.map_congr_left (g := fun q : WeightedNode =>
          satCountOnVars q.vars q.toks) fun q hq => (hstep1 q hq).2.2, hsum]

/-- Exact `#SAT` preservation of `talFinalStage`. -/
theorem talFinalStage_eq {n lT m bKey : ℕ} {stT : RoundState}
    (hm : m ≤ stT.nCur)
    (hgood : ∀ nd ∈ stT.good, GoodNodeInv n stT.nCur lT nd) :
    talFinalStage m bKey stT =
      stT.bad + (stT.good.map fun p => satCountOnVars p.vars p.toks).sum := by
  unfold talFinalStage talFinalUniq
  dsimp only
  set leaves := branchWeightedPass^[stT.nCur - m] (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩)
  set keyed := leaves.map fun q =>
    (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)
  set sorted := radixSortLSB bKey keyed
  set uniq := dedupSorted sorted
  obtain ⟨_, hlv_inv, hlv_sum⟩ := branchWeightedPass_good_inv (n := n) (nT := stT.nCur) (lT := lT)
    (stT.nCur - m) (Nat.sub_le _ _) (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact ⟨rfl, hgood p hp⟩
  have hbf : bruteForceWeighted m (uniq.map fun p => ⟨List.range m, p.1, p.2⟩) =
      (uniq.map fun p => p.2 * satCountOnVars (List.range m) p.1).sum := by
    rw [bruteForceWeighted_eq m _ (fun q hq => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq; simp), List.map_map]; rfl
  have hkey_inj : ∀ a ∈ sorted, ∀ b ∈ sorted, a.1 = b.1 → a.2 = b.2 := fun a ha b hb heq => by
    obtain ⟨qa, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey keyed).mem_iff.1 ha)
    obtain ⟨qb, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey keyed).mem_iff.1 hb)
    exact encNnfToks.injective (List.append_cancel_right heq)
  have hren : (keyed.map fun p => satCountOnVars (List.range m) p.2).sum =
      (leaves.map fun q => satCountOnVars q.vars q.toks).sum := by
    dsimp only [keyed]; rw [List.map_map]
    refine congrArg List.sum <| List.map_congr_left fun q hq => ?_
    obtain ⟨_, H, htok, _, _, hlen, hnd, hlt, hvars⟩ := hlv_inv q hq
    dsimp only at htok hlen hnd hlt hvars
    have hm_eq : q.vars.length = m := by omega
    simp only [Function.comp_apply, htok, ← hm_eq]
    exact satCountOnVars_rename H hnd hlt hvars
  rw [hbf, dedupSorted_weighted_sum (satCountOnVars (List.range m)) sorted hkey_inj,
    ((perm_radixSortLSB bKey keyed).map
      (fun p : KeyTok => satCountOnVars (List.range m) p.2)).sum_eq,
    hren, hlv_sum, List.map_map]
  rfl

private theorem length_encNnfTok_le_of_valid {b : ℕ} {t : NnfTok}
    (ht : (t.tag = 0 ∧ t.varIdx < b) ∨ (t.tag = 1 ∧ t.varIdx < b) ∨
      t = ⟨2, 0⟩ ∨ t = ⟨3, 0⟩ ∨ t = ⟨4, 0⟩ ∨ t = ⟨5, 0⟩) :
    (encNnfTok t).length ≤ b.size + 11 := by
  rw [length_encNnfTok]
  rcases ht with ⟨h, hv⟩ | ⟨h, hv⟩ | rfl | rfl | rfl | rfl
  · have := Nat.size_le_size hv.le; simp only [h]; omega
  · have := Nat.size_le_size hv.le; simp only [h]; omega
  all_goals simp [Nat.size_zero]

/-- Cardinality bound on the deduplicated unique formula list `talFinalUniq`: at most
`(2 * m + 5) ^ (2 * lT + 1)` distinct formulas of leaf size `≤ lT` on `Fin m`. -/
theorem talFinalUniq_length_le {n lT m bKey : ℕ} {stT : RoundState}
    (hm : m ≤ stT.nCur)
    (hgood : ∀ nd ∈ stT.good, GoodNodeInv n stT.nCur lT nd)
    (hbKey : (2 * lT + 1) * (2 * (m.size + 11) + 1) < bKey) :
    (talFinalUniq m bKey stT).length ≤ (2 * m + 5) ^ (2 * lT + 1) := by
  classical
  unfold talFinalUniq
  dsimp only
  set leaves := branchWeightedPass^[stT.nCur - m] (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩)
  set ts := leaves.map fun q => renameNnfToks q.vars q.toks
  rw [show (leaves.map fun q => (toksKey (renameNnfToks q.vars q.toks),
      renameNnfToks q.vars q.toks)) = ts.map fun t => (toksKey t, t) by
    simp only [ts, List.map_map, Function.comp_def]]
  obtain ⟨_, hlv_inv, _⟩ := branchWeightedPass_good_inv (n := n) (nT := stT.nCur) (lT := lT)
    (stT.nCur - m) (Nat.sub_le _ _) (stT.good.map fun p => ⟨p.vars, p.toks, 1⟩) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨rfl, hgood p hp⟩
  have hts_valid : ∀ rt ∈ ts, rt.length ≤ 2 * lT + 1 ∧
      (∀ t ∈ rt, (t.tag = 0 ∧ t.varIdx < m) ∨ (t.tag = 1 ∧ t.varIdx < m) ∨
        t = ⟨2, 0⟩ ∨ t = ⟨3, 0⟩ ∨ t = ⟨4, 0⟩ ∨ t = ⟨5, 0⟩) ∧
      (encNnfToks rt).length < bKey := fun rt hrt => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hrt
    obtain ⟨_, H, htok, hcf, hHL, hlen, _, _, hvars⟩ := hlv_inv q hq
    dsimp only at htok hlen hvars
    have hm_eq : q.vars.length = m := by omega
    have hrt_len : (renameNnfToks q.vars q.toks).length ≤ 2 * lT + 1 := by
      rw [renameNnfToks, List.length_map, htok]
      exact (length_nnfToTokens_le_two_mul_add_one hcf).trans (by omega)
    have htok_val : ∀ t ∈ renameNnfToks q.vars q.toks,
        (t.tag = 0 ∧ t.varIdx < m) ∨ (t.tag = 1 ∧ t.varIdx < m) ∨
          t = ⟨2, 0⟩ ∨ t = ⟨3, 0⟩ ∨ t = ⟨4, 0⟩ ∨ t = ⟨5, 0⟩ := fun t ht => by
      rw [renameNnfToks, htok] at ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      rcases mem_nnfToTokens_valid H hu with ⟨i, hi, h0 | h1, hvi⟩ | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨by simp [renameTok, h0], by
          simpa [renameTok, h0, hvi] using hm_eq ▸ List.idxOf_lt_length_of_mem (hvars i hi)⟩
      · exact Or.inr (Or.inl ⟨by simp [renameTok, h1], by
          simpa [renameTok, h1, hvi] using hm_eq ▸ List.idxOf_lt_length_of_mem (hvars i hi)⟩)
      all_goals simp [renameTok]
    have henc_le : (encNnfToks (renameNnfToks q.vars q.toks)).length ≤
        (2 * lT + 1) * (2 * (m.size + 11) + 1) :=
      (length_encList_le encNnfTok _ (b := m.size + 11) fun t ht =>
        length_encNnfTok_le_of_valid (htok_val t ht)).trans (Nat.mul_le_mul_right _ hrt_len)
    exact ⟨hrt_len, htok_val, henc_le.trans_lt hbKey⟩
  set U := (dedupSorted (radixSortLSB bKey (ts.map fun t => (toksKey t, t)))).map Prod.fst
  have hnd : U.Nodup := by
    let B : ℕ → List KeyTok := fun k =>
      (ts.map fun t => (toksKey t, t)).filter fun p => evalBits bKey p.1 == k
    have hBm : ∀ {k x}, x ∈ B k → ∃ t ∈ ts, x = (toksKey t, t) ∧ evalBits bKey (toksKey t) = k :=
      fun hx => by
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
        exact ⟨t, ht, rfl, beq_iff_eq.1 h2⟩
    rw [show U = (dedupSorted ((List.range (2 ^ bKey)).flatMap B)).map Prod.fst by
      simp only [U, B, radixSortLSB_eq]]
    refine dedupSorted_map_fst_nodup_of_flatMap _ B List.nodup_range (fun k _ x hx y hy => ?_)
      (fun k₁ _ k₂ _ hne x hx y hy => ?_)
    · obtain ⟨t₁, ht₁, rfl, he1⟩ := hBm hx
      obtain ⟨t₂, ht₂, rfl, he2⟩ := hBm hy
      exact congrArg toksKey <| evalBits_toksKey_inj (hts_valid t₁ ht₁).2.2
        (hts_valid t₂ ht₂).2.2 (he1.trans he2.symm)
    · obtain ⟨t₁, _, rfl, he1⟩ := hBm hx
      obtain ⟨t₂, _, rfl, he2⟩ := hBm hy
      exact fun h => hne (by rw [← he1, ← he2, show t₁ = t₂ from h])
  have hsub : ∀ rt ∈ U, rt ∈ ts := fun rt hrt => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hrt
    obtain ⟨kt, hkt, hkt_eq⟩ := List.mem_map.1 (dedupSorted_mem_and_cnt _ p hp).1
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ((perm_radixSortLSB bKey _).mem_iff.1 hkt)
    exact hkt_eq ▸ ht'
  simpa [U] using length_le_pow_of_valid_nnfToks_inj U (fun i => U[i.val])
    (fun i => (hts_valid _ (hsub _ (List.getElem_mem i.isLt))).1)
    (fun i => (hts_valid _ (hsub _ (List.getElem_mem i.isLt))).2.1)
    (fun i₁ i₂ heq => List.nodup_iff_injective_getElem.1 hnd heq)

/-- Bundled large-`n` parameter inequalities ensuring every round of `shrinkRound` satisfies
Håstad shrinkage, McDiarmid concentration, and final radix-sort deduplication bounds. -/
structure TalParamsOK (q C_nat n : ℕ) : Prop where
  hcap : (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64
  h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ))
  halpha : (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) ≤ 1 / 2
  h84C : 84 * C_nat ≤ 2 ^ (talA n / (4 * q))
  h2a4 : (2 ^ talA n) ^ 4 ≤ (talK n) ^ 2
  hm1 : 1 ≤ Nat.nthRoot q n
  hstop_lt_n : 8 * 2 ^ talA n * talStop q n < n
  hstop_rpow : ((8 * 2 ^ talA n * talStop q n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / (4 * q : ℝ))
  hmargin : (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * q : ℝ)) + 64 ≤
    (Nat.nthRoot q (n ^ (q - 10)) : ℝ)
  hdedup : (2 * talM q n + 5) ^ (2 * Nat.nthRoot q (n ^ (q - 10)) + 1) * 2 ^ talM q n ≤
    2 ^ (n - talM q n)

private theorem eventually_talK_ge (K₀ : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, K₀ ≤ talK n := by
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 2 1 1
    (K := (32 * K₀ : ℝ) + 1) (ε := 1 / 2) (by positivity) (by norm_num)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 hlog
  refine Filter.eventually_atTop.2 ⟨2 ^ (max L₀ 1), fun n hn => ?_⟩
  set ℓ := Nat.log 2 (n + 4)
  have hℓ_ge : max L₀ 1 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (hn.trans (by omega))
  have h1 := hL₀ ℓ ((le_max_left _ _).trans hℓ_ge)
  simp only [pow_one, Nat.cast_one] at h1
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (le_max_right L₀ 1).trans hℓ_ge
  have hsqrt : (ℓ : ℝ) ^ ((1 : ℝ) / 2) ≤ (ℓ : ℝ) := by
    calc (ℓ : ℝ) ^ ((1 : ℝ) / 2) ≤ (ℓ : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
      _ = (ℓ : ℝ) := Real.rpow_one _
  have hle_r : ((32 * K₀ : ℝ) + 1) * ((Nat.log 2 (ℓ + 2) : ℝ) + 1) ≤ (ℓ : ℝ) := h1.trans hsqrt
  have hle_nat : K₀ * (32 * (Nat.log 2 (ℓ + 2) + 1)) ≤ ℓ := by
    have hr : (K₀ : ℝ) * (32 * ((Nat.log 2 (ℓ + 2) : ℝ) + 1)) ≤ (ℓ : ℝ) := by
      have hpos : (0 : ℝ) ≤ (Nat.log 2 (ℓ + 2) : ℝ) + 1 := by positivity
      nlinarith only [hle_r, hpos]
    exact_mod_cast hr
  have hdiv : K₀ ≤ ℓ / (32 * (Nat.log 2 (ℓ + 2) + 1)) :=
    (Nat.le_div_iff_mul_le (by positivity)).2 hle_nat
  exact hdiv.trans (le_max_right _ _)

private theorem eventually_talA_ge (A₀ : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, A₀ ≤ talA n := by
  filter_upwards [eventually_talK_ge (2 ^ (3 * A₀ + 3))] with n hk
  have hlog : 3 * A₀ + 3 ≤ Nat.log 2 (talK n) := Nat.le_log_of_pow_le (by decide) hk
  have hdiv : A₀ ≤ 3 * Nat.log 2 (talK n) / 8 := by omega
  exact hdiv.trans (le_max_right _ _)

private theorem talM_cast_le_rpow {q n : ℕ} (hq : 1 ≤ q) :
    (talM q n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) := by
  unfold talM
  push_cast
  have h1 : (Nat.nthRoot q n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (q : ℝ)) := by
    simpa only [one_div] using Nat.cast_nthRoot_le_rpow q n (by omega)
  calc (Nat.nthRoot q n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    _ = ((n : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ = (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), show (1 : ℝ) / (q : ℝ) * 2 = 2 / (q : ℝ) by ring]

private theorem nthRoot_pow_sub_ten_bounds {q n : ℕ} (hq : 10 ≤ q) :
    (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) - 1 ≤ (Nat.nthRoot q (n ^ (q - 10)) : ℝ) ∧
    (Nat.nthRoot q (n ^ (q - 10)) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) := by
  have heq : ((q - 10 : ℕ) : ℝ) / (q : ℝ) = 1 - 10 / (q : ℝ) := by
    rw [Nat.cast_sub hq]
    push_cast
    field_simp
  rw [← Nat.floor_rpow_div_natCast_eq_nthRoot_pow (q - 10) q n (by omega), heq]
  exact ⟨by linarith [Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)))],
    Nat.floor_le (by positivity)⟩

private theorem eventually_rpow_one_sub_ten_div {q : ℕ} (hq : 17 ≤ q) :
    ∀ᶠ n : ℕ in Filter.atTop, (130 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) :=
  ((tendsto_rpow_atTop (sub_pos.2 <| (div_lt_one (by positivity)).2 <| by
    cast_linarith)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 130

/-- Eventually the canonicalizer table size `(2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1)`
fits within `n + 64`. -/
private theorem eventually_talK_table_cap_le :
    ∀ᶠ n : ℕ in Filter.atTop, (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1) ≤ n + 64 := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64), eventually_talK_ge (2 ^ 20)] with n hn64 hk20
  set ℓ := Nat.log 2 (n + 4)
  set d := 32 * (Nat.log 2 (ℓ + 2) + 1)
  have hkd : talK n * d ≤ ℓ := by
    have hk_eq : talK n = ℓ / d := max_eq_right <| Nat.pos_of_ne_zero fun h0 => by
      have : talK n = 1 := by simp [talK, h0]
      omega
    exact hk_eq ▸ Nat.div_mul_le_self ℓ d
  have hbase_lt : 2 * (2 * talK n) + 5 ≤ 2 ^ (Nat.log 2 (ℓ + 2) + 1) := by
    have : 32 * talK n ≤ talK n * d :=
      (Nat.mul_comm _ _).symm ▸ Nat.mul_le_mul_left _ (by dsimp only [d]; omega)
    exact (show 2 * (2 * talK n) + 5 ≤ ℓ + 2 by omega).trans
      (Nat.lt_pow_succ_log_self one_lt_two (ℓ + 2)).le
  have hexp : (2 * (2 * talK n) + 1) * (Nat.log 2 (ℓ + 2) + 1) ≤ ℓ := by
    calc (2 * (2 * talK n) + 1) * (Nat.log 2 (ℓ + 2) + 1)
        ≤ 5 * talK n * (Nat.log 2 (ℓ + 2) + 1) := by gcongr; omega
      _ = talK n * (5 * (Nat.log 2 (ℓ + 2) + 1)) := by ring
      _ ≤ talK n * d := by gcongr; dsimp only [d]; omega
      _ ≤ ℓ := hkd
  calc (2 * (2 * talK n) + 5) ^ (2 * (2 * talK n) + 1)
      ≤ (2 ^ (Nat.log 2 (ℓ + 2) + 1)) ^ (2 * (2 * talK n) + 1) := Nat.pow_le_pow_left hbase_lt _
    _ = 2 ^ ((Nat.log 2 (ℓ + 2) + 1) * (2 * (2 * talK n) + 1)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Nat.mul_comm _ _ ▸ hexp)
    _ ≤ n + 64 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)

/-- Eventually the final radix-sort deduplication count times `2 ^ talM q n`
is at most `2 ^ (n - talM q n)`. -/
private theorem eventually_talM_dedup_le {q : ℕ} (hq : 17 ≤ q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 * talM q n + 5) ^ (2 * Nat.nthRoot q (n ^ (q - 10)) + 1) * 2 ^ talM q n ≤
        2 ^ (n - talM q n) := by
  have hq17 : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ev_log1 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 1
    (K := 6) (ε := 10 / (q : ℝ)) (by norm_num) (by positivity)
  have ev_rpow_2q : ∀ᶠ n : ℕ in Filter.atTop,
      2 * (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) + 5 ≤ (n : ℝ) / 2 := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) - 2 / (q : ℝ)))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by
        have : (2 : ℝ) / (q : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        linarith)).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop 14, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsplit : (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) * (n : ℝ) ^ ((1 : ℝ) - 2 / (q : ℝ)) := by
      rw [← Real.rpow_add hn_pos, show (2 : ℝ) / q + (1 - 2 / q) = 1 by ring, Real.rpow_one]
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    nlinarith [hsplit, mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / q))]
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64), ev_log1, ev_rpow_2q,
    eventually_rpow_one_sub_ten_div hq] with n hn64 hlog1 hr2q hr10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htalM_rpow : (talM q n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) := talM_cast_le_rpow (by omega)
  have hm_le_half : 2 * talM q n ≤ n := by
    exact_mod_cast (show ((2 * talM q n : ℕ) : ℝ) ≤ (n : ℝ) by cast_linarith)
  set M := Nat.nthRoot q (n ^ (q - 10))
  have hbase_pow : 2 * talM q n + 5 ≤ 2 ^ (Nat.log 2 n + 1) :=
    (show 2 * talM q n + 5 ≤ n by
      exact_mod_cast (show ((2 * talM q n + 5 : ℕ) : ℝ) ≤ (n : ℝ) by cast_linarith)).trans
      (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hM_rpow : (M : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ)) :=
    (nthRoot_pow_sub_ten_bounds (q := q) (n := n) (by omega)).2
  have hprod_le : (Nat.log 2 n + 1) * (2 * M + 1) + 2 * talM q n ≤ n := by
    simp only [Nat.add_zero, pow_one, Nat.cast_one] at hlog1
    have h1 : 6 * ((Nat.log 2 n : ℝ) + 1) * (2 * (M : ℝ) + 1) ≤ 3 * (n : ℝ) :=
      calc 6 * ((Nat.log 2 n : ℝ) + 1) * (2 * (M : ℝ) + 1)
          ≤ (n : ℝ) ^ ((10 : ℝ) / q) * (3 * (n : ℝ) ^ ((1 : ℝ) - 10 / q)) := by
            gcongr
            linarith
        _ = 3 * (n : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add hn_pos,
              show (10 : ℝ) / q + (1 - 10 / q) = 1 by ring, Real.rpow_one]
    exact_mod_cast (show (((Nat.log 2 n + 1) * (2 * M + 1) + 2 * talM q n : ℕ) : ℝ) ≤ (n : ℝ) by
      cast_linarith)
  have hmul : 2 ^ talM q n * ((2 * talM q n + 5) ^ (2 * M + 1) * 2 ^ talM q n) ≤
      2 ^ talM q n * 2 ^ (n - talM q n) :=
    calc 2 ^ talM q n * ((2 * talM q n + 5) ^ (2 * M + 1) * 2 ^ talM q n)
        = (2 * talM q n + 5) ^ (2 * M + 1) * 2 ^ (2 * talM q n) := by
            rw [show 2 * talM q n = talM q n + talM q n by omega, pow_add]; ring
      _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ (2 * M + 1) * 2 ^ (2 * talM q n) := by gcongr
      _ = 2 ^ ((Nat.log 2 n + 1) * (2 * M + 1) + 2 * talM q n) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hprod_le
      _ = 2 ^ talM q n * 2 ^ (n - talM q n) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)

theorem exists_talParamsOK {q C_nat : ℕ} (hq : 17 ≤ q) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, TalParamsOK q C_nat n := by
  have hq17 : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ev_log6 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 4 0 6
    (K := 3200) (ε := 1 / (4 * (q : ℝ))) (by norm_num) (by positivity)
  have ev_rpow_3_4q : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / (4 * (q : ℝ))) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 3 / (4 * (q : ℝ)))).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 64), eventually_talK_ge (2 ^ 20),
    eventually_talA_ge (max (Nat.log 2 (12 * C_nat + 1) + 4)
      (4 * q * (Nat.log 2 (84 * C_nat + 1) + 1))),
    eventually_talK_table_cap_le, eventually_talM_dedup_le hq,
    ev_log6, ev_rpow_3_4q, eventually_rpow_one_sub_ten_div hq] with
    n hn64 hk20 ha_big hcap hdedup hlog6 hr34 hr10
  have hlogK20 : 20 ≤ Nat.log 2 (talK n) := Nat.le_log_of_pow_le (by decide) hk20
  have ha_eq : talA n = 3 * Nat.log 2 (talK n) / 8 := max_eq_right (by omega)
  have ha_ge1 : Nat.log 2 (12 * C_nat + 1) + 4 ≤ talA n := (le_max_left _ _).trans ha_big
  have ha_ge2 : 4 * q * (Nat.log 2 (84 * C_nat + 1) + 1) ≤ talA n := (le_max_right _ _).trans ha_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h9k : 9 / (talK n : ℝ) ≤ (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) := by
    have hnat : 9 * (2 ^ talA n) ^ 2 ≤ talK n :=
      calc 9 * (2 ^ talA n) ^ 2
          ≤ 16 * 2 ^ (2 * talA n) := by
            rw [← pow_mul, Nat.mul_comm (talA n) 2]
            omega
        _ = 2 ^ (2 * talA n + 4) := by
            rw [pow_add]
            ring
        _ ≤ 2 ^ Nat.log 2 (talK n) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ talK n := Nat.pow_log_le_self 2 (by omega)
    have hrpow_le : (2 ^ talA n : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤ (2 ^ talA n : ℝ) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow)
        (sub_le_self _ (by positivity))).trans_eq (Real.rpow_natCast _ 2)
    have hprod : (9 : ℝ) * (2 ^ talA n : ℝ) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) ≤ (talK n : ℝ) :=
      (by gcongr : (9 : ℝ) * _ ≤ 9 * (2 ^ talA n : ℝ) ^ 2).trans (by exact_mod_cast hnat)
    rw [one_div, Real.inv_rpow (by positivity), ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have halpha : (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) ≤ 1 / 2 := by
    have hdiv : talA n / (2 * q) ≤ talA n / 2 := Nat.div_le_div_left (by omega) (by omega)
    have h12_le : 12 * C_nat ≤ 2 ^ (2 * talA n - (talA n / (2 * q) + 1)) :=
      ((show 12 * C_nat < 12 * C_nat + 1 by omega).trans
        (Nat.lt_pow_succ_log_self one_lt_two _)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [div_le_iff₀ (by positivity)]
    cast_linarith [h12_le]
  have h84C : 84 * C_nat ≤ 2 ^ (talA n / (4 * q)) :=
    ((show 84 * C_nat < 84 * C_nat + 1 by omega).trans
      (Nat.lt_pow_succ_log_self one_lt_two _)).le.trans
      (Nat.pow_le_pow_right (by decide)
        ((Nat.le_div_iff_mul_le (by omega)).2 (Nat.mul_comm _ _ ▸ ha_ge2)))
  have h2a4 : (2 ^ talA n) ^ 4 ≤ (talK n) ^ 2 :=
    calc (2 ^ talA n) ^ 4 = 2 ^ (4 * talA n) := by rw [← pow_mul, Nat.mul_comm (talA n) 4]
      _ ≤ 2 ^ (2 * Nat.log 2 (talK n)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ Nat.log 2 (talK n)) ^ 2 := by rw [Nat.mul_comm, pow_mul]
      _ ≤ (talK n) ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
  have hstop_rpow :
      ((8 * 2 ^ talA n * talStop q n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / (4 * q : ℝ)) := by
    have hklog : talK n ≤ Nat.log 2 (n + 4) := by
      have := two_mul_talK_le_log n
      omega
    have hnat_le : 8 * 2 ^ talA n * talStop q n ≤ 3200 * (Nat.log 2 (n + 4)) ^ 6 * talM q n :=
      calc 8 * 2 ^ talA n * (200 * talM q n * (talK n) ^ 5)
          ≤ 8 * (2 * talK n) * (200 * talM q n * (talK n) ^ 5) := by
            gcongr
            exact two_pow_talA_le n
        _ = 3200 * (talK n) ^ 6 * talM q n := by ring
        _ ≤ 3200 * (Nat.log 2 (n + 4)) ^ 6 * talM q n := by gcongr
    simp only [Nat.cast_zero, add_zero] at hlog6
    calc ((8 * 2 ^ talA n * talStop q n : ℕ) : ℝ)
        ≤ (3200 * (Nat.log 2 (n + 4) : ℝ) ^ 6) * (talM q n : ℝ) := by exact_mod_cast hnat_le
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (4 * q)) * (n : ℝ) ^ ((2 : ℝ) / q) := by
          gcongr
          exact talM_cast_le_rpow (by omega)
      _ = (n : ℝ) ^ ((9 : ℝ) / (4 * q)) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          field_simp
          ring
  have hmargin : (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * q : ℝ)) + 64 ≤
      (Nat.nthRoot q (n ^ (q - 10)) : ℝ) := by
    have hlo := (nthRoot_pow_sub_ten_bounds (q := q) (n := n) (by omega)).1
    have hmul : (n : ℝ) ^ ((1 : ℝ) - 10 / q - 3 / (4 * q)) * 2 ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / q) :=
      calc _ ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / q - 3 / (4 * q)) * (n : ℝ) ^ ((3 : ℝ) / (4 * q)) := by
            gcongr
        _ = (n : ℝ) ^ ((1 : ℝ) - 10 / q) := by
            rw [← Real.rpow_add hn_pos]
            congr 1
            ring
    linarith
  exact ⟨hcap, h9k, halpha, h84C, h2a4,
    (Nat.le_nthRoot_iff (by omega)).2 (by simp only [one_pow]; omega),
    (by
      exact_mod_cast hstop_rpow.trans_lt
        ((Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n))
          ((div_lt_one (by positivity)).2 (by linarith))).trans_eq (Real.rpow_one _))),
    hstop_rpow, hmargin, hdedup⟩

/-- Elementary positivity and threshold lower bounds derived from `TalParamsOK`. -/
private theorem TalParamsOK.stop_bounds {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) :
    1 ≤ talK n ∧ 1 ≤ talA n ∧ 1 ≤ talM q n ∧ talM q n ≤ talStop q n ∧ 200 ≤ talStop q n := by
  have hk1 : 1 ≤ talK n := le_max_left _ _
  have ha1 : 1 ≤ talA n := le_max_left _ _
  have hm1' : 1 ≤ talM q n := by unfold talM; exact Nat.one_le_pow _ _ hp.hm1
  have hk5 : 1 ≤ (talK n) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine ⟨hk1, ha1, hm1', ?_, ?_⟩
  · unfold talStop
    calc talM q n = 1 * talM q n * 1 := by ring
      _ ≤ 200 * talM q n * (talK n) ^ 5 := by gcongr; omega
  · unfold talStop
    calc 200 = 200 * 1 * 1 := by ring
      _ ≤ 200 * talM q n * (talK n) ^ 5 := by gcongr

private theorem TalParamsOK.hn16 {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) : 16 ≤ n := by
  have h2a : 2 ≤ 2 ^ talA n := Nat.le_self_pow (by have := hp.stop_bounds.2.1; omega) 2
  have := hp.stop_bounds.2.2.2.2
  have := hp.hstop_lt_n
  nlinarith

private theorem TalParamsOK.hm_le_half {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) :
    2 * talM q n ≤ n := by
  have h2a : 2 ≤ 2 ^ talA n := Nat.le_self_pow (by have := hp.stop_bounds.2.1; omega) 2
  have := hp.stop_bounds.2.2.2.1
  have := hp.hstop_lt_n
  nlinarith

private theorem exp_neg_le_inv_two_pow (r : ℕ) :
    Real.exp (-(r : ℝ)) ≤ ((2 ^ r : ℕ) : ℝ)⁻¹ := by
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  calc ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r := by push_cast; rfl
    _ ≤ (Real.exp 1) ^ r := by gcongr
    _ = Real.exp (r : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]

/-- Binomial tail bound `exp (-n' / (2 * (2 ^ talA n) ^ 2)) ≤ 1 / 4` whenever `1 ≤ talM q n` and
`7 * 2 ^ talA n * talStop q n ≤ n'`. -/
private theorem tal_binom_tail_le_quarter {q n n' : ℕ} (hm1 : 1 ≤ talM q n)
    (hn'_ge : 7 * 2 ^ talA n * talStop q n ≤ n') :
    Real.exp (-((n' : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤ 1 / 4 := by
  set a := talA n
  have h2_le : (2 : ℝ) ≤ (n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : 4 * (2 ^ a) ^ 2 ≤ n' := by
      have h2a : 2 ^ a ≤ 2 * talK n := two_pow_talA_le n
      have h3 : 8 * talK n ≤ 7 * talStop q n := by
        unfold talStop
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hm1)
          (Nat.le_self_pow (by decide : 5 ≠ 0) (talK n))
        omega
      calc 4 * (2 ^ a) ^ 2 = (4 * 2 ^ a) * 2 ^ a := by ring
        _ ≤ (7 * talStop q n) * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
        _ = 7 * 2 ^ a * talStop q n := by ring
        _ ≤ n' := hn'_ge
    cast_linarith [hnat]
  calc Real.exp (-((n' : ℝ) / (2 * ((2 ^ a : ℕ) : ℝ) ^ 2)))
      ≤ Real.exp (-(2 : ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ ((2 ^ 2 : ℕ) : ℝ)⁻¹ := exp_neg_le_inv_two_pow 2
    _ = 1 / 4 := by norm_num

/-- McDiarmid tail bound for oversized nodes in one shrinkage round: at most
`(2 ^ (2 * talM q n))⁻¹`. -/
private theorem tal_mcdiarmid_tail_le_inv_two_pow {q C_nat n nCur lCur : ℕ}
    (hC1 : 1 ≤ C_nat) (hp : TalParamsOK q C_nat n)
    (hnCur_ge : 8 * 2 ^ talA n * talStop q n ≤ nCur) :
    let k := talK n
    let dMax := 10 * lCur / nCur
    let bX := roundBX q C_nat ⟨⟨n, buildMinNnfTable (2 * k) (n + 64)⟩, nCur, lCur⟩
    (if dMax * lCur = 0 then (0 : ℝ)
      else Real.exp (-(2 * (bX : ℝ) ^ 2 /
        ((2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) ≤
      ((2 ^ (2 * talM q n) : ℕ) : ℝ)⁻¹ := by
  intro k dMax bX
  set a := talA n
  set m := talM q n
  set eShrink := 2 * a - (a / (2 * q) + 1)
  obtain ⟨hk1, ha1, hm1', _, hstop200⟩ := hp.stop_bounds
  have hnCur_pos : 0 < nCur :=
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos a)) (by omega)).trans_le hnCur_ge
  split_ifs with h0
  · positivity
  · have hd_pos : 0 < dMax := Nat.pos_of_ne_zero fun hd0 => h0 (by simp [hd0])
    have hl_pos : 0 < lCur := Nat.pos_of_ne_zero fun hl0 => h0 (by simp [hl0])
    have hbX_ge : (lCur : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2 ≤ (bX : ℝ) := by
      have h2e_le : 2 ^ eShrink ≤ (2 ^ a) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm a 2]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      have hnat : lCur ≤ (2 ^ a) ^ 2 * bX :=
        (Nat.le_mul_of_pos_left lCur (by omega : 0 < 3 * C_nat)).trans <|
          (Nat.lt_mul_div_succ (3 * C_nat * lCur) (Nat.two_pow_pos eShrink)).le.trans <|
            Nat.mul_le_mul h2e_le (by dsimp [bX, roundBX, roundHdr, eShrink, a]; omega)
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast hnat
    have hdMax_le_r : (dMax : ℝ) ≤ 10 * (lCur : ℝ) / (nCur : ℝ) :=
      (le_div_iff₀ (by positivity)).2 (by exact_mod_cast Nat.div_mul_le_self (10 * lCur) nCur)
    have hmain_r : 160 * (m : ℝ) * (k : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ) ^ 4 ≤ (nCur : ℝ) := by
      have hnat : 160 * m * k ^ 2 * (2 ^ a) ^ 4 ≤ nCur :=
        calc 160 * m * k ^ 2 * (2 ^ a) ^ 4
            ≤ 160 * m * k ^ 2 * k ^ 2 := Nat.mul_le_mul_left _ hp.h2a4
          _ ≤ 160 * m * k ^ 2 * k ^ 2 * k := Nat.le_mul_of_pos_right _ hk1
          _ ≤ 3200 * m * k ^ 5 := by
              have : 160 * m * k ^ 2 * k ^ 2 * k = 160 * (m * k ^ 5) := by ring
              have : 3200 * m * k ^ 5 = 3200 * (m * k ^ 5) := by ring
              omega
          _ = 8 * 2 * talStop q n := by unfold talStop; ring
          _ ≤ 8 * 2 ^ a * talStop q n := by
              gcongr
              exact Nat.le_self_pow (by omega) 2
          _ ≤ nCur := hnCur_ge
      exact_mod_cast hnat
    have hexp_ge : ((2 * m : ℕ) : ℝ) ≤ 2 * (bX : ℝ) ^ 2 /
        ((2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      calc ((2 * m : ℕ) : ℝ) * ((2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))
          ≤ ((2 * m : ℕ) : ℝ) *
              ((2 * (k : ℝ)) ^ 2 * (4 * (10 * (lCur : ℝ) / (nCur : ℝ)) * (lCur : ℝ))) := by gcongr
        _ ≤ 2 * ((lCur : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) ^ 2 := by
            rw [div_pow, ← pow_mul, show (2 * 2 : ℕ) = 4 by decide]
            push_cast
            have hdiv :
                2 * (m : ℝ) *
                  ((2 * (k : ℝ)) ^ 2 * (4 * (10 * (lCur : ℝ) / (nCur : ℝ)) * (lCur : ℝ))) =
                (2 * (lCur : ℝ) ^ 2 / ((nCur : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4)) *
                  (160 * (m : ℝ) * (k : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ) ^ 4) := by
              field_simp
              ring
            rw [hdiv]
            calc _ ≤ (2 * (lCur : ℝ) ^ 2 / ((nCur : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4)) * (nCur : ℝ) := by
                  gcongr
              _ = 2 * ((lCur : ℝ) ^ 2 / (2 ^ a : ℝ) ^ 4) := by
                  push_cast
                  field_simp
        _ ≤ 2 * (bX : ℝ) ^ 2 := by gcongr
    exact (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_inv_two_pow (2 * m))

/-- Instantiate Håstad's shrinkage bound (`Hastad.expected_formulaSize_restrict_le`) at restriction
probability `p = 1 / 2 ^ talA n` into the integer-constant `p ^ (2 - 1 / (2 * q))` bound required
by `talSharpSAT`. -/
theorem exists_tal_hastad_shrinkage_const {q : ℕ} (hq : 1 ≤ q) :
    ∃ C_nat : ℕ, 1 ≤ C_nat ∧
      ∀ {n : ℕ} (G : DMFormula n),
        ∑ ρ : PartialAssignment (Fin n),
            rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
          ((C_nat : ℝ) / 2 - 1 / 2) *
            (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
            (G.leafSize : ℝ) + 3 := by
  set δ : ℝ := 1 / (2 * (q : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_r : ℝ := 24000 / (δ * Real.log 2) ^ 2 + 1
  refine ⟨2 * Nat.ceil C_r + 2, by omega, fun {n} G => ?_⟩
  set a : ℕ := talA n
  have ha1 : 1 ≤ a := le_max_left _ _
  set p : ℝ := 1 / (2 ^ a : ℝ)
  have hp0 : 0 < p := by positivity
  have h2a_ge2 : (2 : ℝ) ≤ (2 ^ a : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) 2
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hsh := Hastad.expected_formulaSize_restrict_le (p := p) hp0 hp1 G.toFormula
  rw [rpExpect, show G.toFormula.eval interpretation = G.eval from
    funext (DMFormula.eval_toFormula G), DMFormula.leafSize_toFormula] at hsh
  set L : ℝ := (G.leafSize : ℝ)
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  set M : ℝ := Real.logb 2 (max 2 (min (1 / p) L))
  have hM_ge1 : 1 ≤ M := by
    simpa [M, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (le_max_left 2 (min (1 / p) L))
  have hM_le_a : M ≤ (a : ℝ) := by
    have hmax_le : max 2 (min (1 / p) L) ≤ (2 ^ a : ℝ) :=
      max_le h2a_ge2 ((min_le_left _ _).trans_eq (by simp [p]))
    have hmax_pos : (0 : ℝ) < max 2 (min (1 / p) L) :=
      lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
    simpa [M, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using
      Real.logb_le_logb_of_le (b := 2) (by norm_num) hmax_pos hmax_le
  have hM_prod : M * Real.sqrt M ≤ (a : ℝ) ^ 2 := by
    have hsqrt_le : Real.sqrt M ≤ M :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    nlinarith
  have ha_sq_le : (a : ℝ) ^ 2 ≤ (2 / (δ * Real.log 2) ^ 2) * (2 ^ a : ℝ) ^ δ := by
    set x : ℝ := (a : ℝ) * δ * Real.log 2
    have hx0 : 0 ≤ x := by positivity
    have hexp_ge : x ^ 2 / 2 ≤ (2 ^ a : ℝ) ^ δ := by
      have hsum := Real.sum_le_exp_of_nonneg hx0 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have hexp_eq : Real.exp x = (2 ^ a : ℝ) ^ δ := by
        rw [← Real.rpow_natCast (2 : ℝ) a, ← Real.rpow_mul (by norm_num),
          Real.rpow_def_of_pos (by norm_num)]
        congr 1
        dsimp only [x]
        ring
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : x ^ 2 / 2 = ((δ * Real.log 2) ^ 2 / 2) * (a : ℝ) ^ 2 := by
      dsimp only [x]
      ring
    linarith
  have hp_rpow : p ^ 2 * (2 ^ a : ℝ) ^ δ = p ^ ((2 : ℝ) - δ) := by
    have hinv : (2 ^ a : ℝ) ^ δ = p ^ (-δ) := by
      rw [Real.rpow_neg hp0.le, ← Real.inv_rpow hp0.le]; simp [p]
    rw [hinv, ← Real.rpow_natCast p 2, ← Real.rpow_add hp0, Nat.cast_ofNat, ← sub_eq_add_neg]
  have hterm1 : 12000 * p ^ 2 * L * M * Real.sqrt M ≤
      (24000 / (δ * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) * L :=
    calc 12000 * p ^ 2 * L * M * Real.sqrt M = 12000 * p ^ 2 * L * (M * Real.sqrt M) := by ring
      _ ≤ 12000 * p ^ 2 * L * (a : ℝ) ^ 2 := by gcongr
      _ ≤ 12000 * p ^ 2 * L * ((2 / (δ * Real.log 2) ^ 2) * (2 ^ a : ℝ) ^ δ) := by gcongr
      _ = (24000 / (δ * Real.log 2) ^ 2) * (p ^ 2 * (2 ^ a : ℝ) ^ δ) * L := by ring
      _ = (24000 / (δ * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) * L := by rw [hp_rpow]
  have hterm2 : 2 * p * Real.sqrt L ≤ p ^ ((2 : ℝ) - δ) * L + 3 := by
    have hamgm : 2 * p * Real.sqrt L ≤ p ^ 2 * L + 1 := by
      nlinarith [sq_nonneg (p * Real.sqrt L - 1), Real.sq_sqrt hL0, mul_pow p (Real.sqrt L) 2]
    have hp2_le : p ^ 2 ≤ p ^ ((2 : ℝ) - δ) :=
      (Real.rpow_natCast p 2).symm ▸ Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by cast_linarith)
    nlinarith [mul_le_mul_of_nonneg_right hp2_le hL0]
  have hCr_mul : C_r * (p ^ ((2 : ℝ) - δ) * L) ≤
      (((2 * Nat.ceil C_r + 2 : ℕ) : ℝ) / 2 - 1 / 2) * (p ^ ((2 : ℝ) - δ) * L) := by
    gcongr; cast_linarith [Nat.le_ceil C_r]
  have hCr_split : C_r * (p ^ ((2 : ℝ) - δ) * L) =
      (24000 / (δ * Real.log 2) ^ 2) * p ^ ((2 : ℝ) - δ) * L + p ^ ((2 : ℝ) - δ) * L := by
    dsimp only [C_r]; ring
  linarith

private theorem shrinkRound_active_step {q C_nat n l0 : ℕ} (hq : 1 ≤ q)
    (hC : ∀ (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hp : TalParamsOK q C_nat n)
    (nCur lCur badCount : ℕ) (goodNodes : List FormulaNode)
    (hnCur_le : nCur ≤ n) (hlCur_le : lCur ≤ l0 + 64)
    (hgd : ∀ nd ∈ goodNodes, GoodNodeInv n nCur lCur nd)
    (hglen : goodNodes.length ≤ 2 ^ (n - nCur))
    (hfl : roundStopFlag q (roundHdr
      ⟨⟨n, buildMinNnfTable (2 * talK n) (n + 64)⟩, nCur, lCur, goodNodes, badCount⟩) =
      false) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let st' := shrinkRound q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩
    st'.env = ⟨n, table⟩ ∧
    st'.nCur = (nCur - nCur / 10) / (2 * 2 ^ talA n) ∧
    st'.lCur = 2 * roundBX q C_nat ⟨⟨n, table⟩, nCur, lCur⟩ ∧
    talStop q n ≤ st'.nCur ∧ st'.nCur ≤ nCur / 2 ∧
    st'.lCur ≤ l0 + 64 ∧
    st'.bad + (st'.good.map fun p => satCountOnVars p.vars p.toks).sum =
      badCount + (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum ∧
    (∀ nd ∈ st'.good, GoodNodeInv n st'.nCur st'.lCur nd) ∧
    st'.good.length ≤ 2 ^ (n - st'.nCur) ∧
    roundWork q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩ ≤
      2 * 2 ^ (n - talM q n) := by
  intro table st'
  have hC1 : 1 ≤ C_nat := one_le_of_hastad_bound (by have := hp.hn16; omega) hC
  set m := talM q n
  obtain ⟨_, _, hm1', hm_le_stop, _⟩ := hp.stop_bounds
  obtain ⟨hnCur_ge, hnCur_20⟩ := roundStopFlag_eq_false_iff.1 hfl
  dsimp only [roundHdr] at hnCur_ge hnCur_20
  set a := talA n
  set n' := nCur - nCur / 10
  set mLo := n' / (2 * 2 ^ a)
  set eShrink := 2 * a - (a / (2 * q) + 1)
  set lNext := 2 * roundBX q C_nat ⟨⟨n, table⟩, nCur, lCur⟩
  have hn'_ge : 7 * 2 ^ a * talStop q n ≤ n' := by
    have h8 : 8 * (2 ^ a * talStop q n) ≤ nCur := (Nat.mul_assoc 8 (2 ^ a) _).symm ▸ hnCur_ge
    have h7 : 7 * 2 ^ a * talStop q n = 7 * (2 ^ a * talStop q n) := by ring
    dsimp only [n'] at *; omega
  have hmLo_ge : talStop q n ≤ mLo :=
    (Nat.le_div_iff_mul_le (by positivity)).2 <| by
      have : talStop q n * (2 * 2 ^ a) = 2 * (2 ^ a * talStop q n) := by ring
      have : 7 * 2 ^ a * talStop q n = 7 * (2 ^ a * talStop q n) := by ring
      omega
  have hmLo_le_half : mLo ≤ nCur / 2 :=
    (Nat.div_le_div_left (by have := Nat.one_le_two_pow (n := a); omega) (by decide)).trans
      (Nat.div_le_div_right (Nat.sub_le _ _))
  obtain ⟨h1, h2a, h2b, h3, h4, h5, h6⟩ :=
    shrinkRound_spec hq hp.hcap hC hp.h9k (not_or.2 ⟨not_lt.2 hnCur_ge, not_lt.2 hnCur_20⟩)
      (tal_binom_tail_le_quarter hm1' hn'_ge) goodNodes badCount hgd
  have hlNext_le : lNext ≤ l0 + 64 := by
    have hr1 : (((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) : ℝ) ≤
        (3 * (C_nat : ℝ) * (lCur : ℝ)) / (2 ^ eShrink : ℝ) :=
      (le_div_iff₀ (by positivity)).2 (by exact_mod_cast Nat.div_mul_le_self (3 * C_nat * lCur) _)
    have hmul := mul_le_mul_of_nonneg_right hp.halpha (Nat.cast_nonneg lCur)
    have hcast : (lNext : ℝ) = 2 * (((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) : ℝ) + 32 := by
      dsimp only [lNext, roundBX, eShrink, a]; push_cast; ring
    have hring : 2 * ((3 * (C_nat : ℝ) * (lCur : ℝ)) / (2 ^ eShrink : ℝ)) =
        (6 * (C_nat : ℝ)) / (2 ^ eShrink : ℝ) * (lCur : ℝ) := by ring
    exact_mod_cast (show (lNext : ℝ) ≤ ((l0 + 64 : ℕ) : ℝ) by cast_linarith [hlCur_le])
  have hmLo_le_nCur : mLo ≤ nCur := hmLo_le_half.trans (Nat.div_le_self _ _)
  have hgood_pow : goodNodes.length * 2 ^ (nCur - mLo) ≤ 2 ^ (n - mLo) :=
    (Nat.mul_le_mul_right _ hglen).trans_eq (by rw [← pow_add]; congr 1; omega)
  have hbad_work : (roundBadNext q C_nat
      ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩).length * 2 ^ mLo ≤ 2 ^ (n - m) := by
    set badN := roundBadNext q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩
    have hbad_r : (badN.length : ℝ) ≤
        (goodNodes.length : ℝ) * (2 ^ (nCur - mLo) : ℝ) * ((2 ^ (2 * m) : ℕ) : ℝ)⁻¹ :=
      h6.trans (by gcongr; exact tal_mcdiarmid_tail_le_inv_two_pow hC1 hp hnCur_ge)
    have hnat : 2 ^ (2 * m) * badN.length ≤ goodNodes.length * 2 ^ (nCur - mLo) := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hbad_r
      exact_mod_cast (show ((2 ^ (2 * m) * badN.length : ℕ) : ℝ) ≤
        ((goodNodes.length * 2 ^ (nCur - mLo) : ℕ) : ℝ) by cast_linarith)
    have hmul : 2 ^ (2 * m) * (badN.length * 2 ^ mLo) ≤ 2 ^ (2 * m) * 2 ^ (n - 2 * m) :=
      calc 2 ^ (2 * m) * (badN.length * 2 ^ mLo)
          = 2 ^ (2 * m) * badN.length * 2 ^ mLo := (Nat.mul_assoc _ _ _).symm
        _ ≤ 2 ^ (n - mLo) * 2 ^ mLo := Nat.mul_le_mul_right _ (hnat.trans hgood_pow)
        _ = 2 ^ (2 * m) * 2 ^ (n - 2 * m) := by
            rw [← pow_add, ← pow_add, Nat.sub_add_cancel (hmLo_le_nCur.trans hnCur_le),
              Nat.add_sub_of_le hp.hm_le_half]
    exact (Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hwork : roundWork q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩ ≤
      2 * 2 ^ (n - m) := by
    unfold roundWork
    dsimp only [table]
    rw [hfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1' : goodNodes.length * 2 ^ (nCur - mLo) ≤ 2 ^ (n - m) :=
      hgood_pow.trans (Nat.pow_le_pow_right (by decide) (by omega))
    dsimp only [mLo, n', a, table] at h1' hbad_work
    omega
  exact ⟨h1, h2a, h2b, h2a ▸ hmLo_ge, h2a ▸ hmLo_le_half, h2b ▸ hlNext_le, h3,
    h2a ▸ h2b ▸ h4, h2a ▸ (h5.trans hgood_pow), hwork⟩

/-- One-round step cost expression for `shrinkRound q C_nat` at exponent `dSR`. -/
@[expose]
def talSrCost (q C_nat dSR : ℕ) (st : RoundState) : ℕ :=
  (encRoundState st).length + (roundWork q C_nat st + 1) *
    ((encRoundHdr (roundHdr st)).length +
      listMax (fun r => (encFormulaNode r).length) st.good +
      st.good.length.size + (encNat st.bad).length + 1) ^ dSR

private theorem goodNodeInv_init (x : Σ n, Formula signature n) :
    GoodNodeInv x.1 x.1 (leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)))
      ⟨List.range x.1, simplifyNnfToks (formulaTokensToNnf x.2.tokens)⟩ := by
  have htok : simplifyNnfToks (formulaTokensToNnf x.2.tokens) =
      nnfToTokens (nnfSimplify (nnfOfDeMorgan x.2)) := by
    simp only [formulaTokensToNnf_eq, simplifyNnfToks_eq]
  exact ⟨nnfSimplify (nnfOfDeMorgan x.2), htok, nnfSimplify_isConstOrNoConst _,
    by simp only [htok, leafCountToks_nnfToTokens, le_rfl], List.length_range,
    List.nodup_range, fun u hu => List.mem_range.1 hu, fun i _ => List.mem_range.2 i.isLt⟩

/-- Uniform invariants preserved across every iteration `t` of `shrinkRound q C_nat` starting from
`talInitState x`. -/
private theorem shrinkRound_iterate_inv {q C_nat : ℕ} (hq : 1 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hp : TalParamsOK q C_nat x.1) (t : ℕ) :
    ((shrinkRound q C_nat)^[t] (talInitState x)).env =
      ⟨x.1, buildMinNnfTable (2 * talK x.1) (x.1 + 64)⟩ ∧
    talStop q x.1 ≤ ((shrinkRound q C_nat)^[t] (talInitState x)).nCur ∧
    ((shrinkRound q C_nat)^[t] (talInitState x)).nCur ≤ x.1 ∧
    ((shrinkRound q C_nat)^[t] (talInitState x)).lCur ≤
      leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64 ∧
    ((shrinkRound q C_nat)^[t] (talInitState x)).bad +
      (((shrinkRound q C_nat)^[t] (talInitState x)).good.map
        fun p => satCountOnVars p.vars p.toks).sum =
      satCountOnVars (List.range x.1) (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ∧
    (∀ nd ∈ ((shrinkRound q C_nat)^[t] (talInitState x)).good,
      GoodNodeInv x.1 ((shrinkRound q C_nat)^[t] (talInitState x)).nCur
        ((shrinkRound q C_nat)^[t] (talInitState x)).lCur nd) ∧
    ((shrinkRound q C_nat)^[t] (talInitState x)).good.length ≤
      2 ^ (x.1 - ((shrinkRound q C_nat)^[t] (talInitState x)).nCur) ∧
    roundWork q C_nat ((shrinkRound q C_nat)^[t] (talInitState x)) ≤
      2 * 2 ^ (x.1 - talM q x.1) := by
  set n := x.1
  set initToks := simplifyNnfToks (formulaTokensToNnf x.2.tokens)
  set l0 := leafCountToks initToks
  set table := buildMinNnfTable (2 * talK n) (n + 64)
  have hcore : ∀ k,
      let stk := (shrinkRound q C_nat)^[k] (talInitState x)
      stk.env = ⟨n, table⟩ ∧
      talStop q n ≤ stk.nCur ∧ stk.nCur ≤ n ∧
      stk.lCur ≤ l0 + 64 ∧
      stk.bad + (stk.good.map fun p => satCountOnVars p.vars p.toks).sum =
        satCountOnVars (List.range n) initToks ∧
      (∀ nd ∈ stk.good, GoodNodeInv n stk.nCur stk.lCur nd) ∧
      stk.good.length ≤ 2 ^ (n - stk.nCur) := fun k => by
    induction k with
    | zero =>
      refine ⟨rfl, (Nat.le_mul_of_pos_left _ (by positivity)).trans hp.hstop_lt_n.le, le_rfl,
        Nat.le_add_right _ _, by simp [talInitState, n, initToks], fun nd hnd => ?_,
        by simp [talInitState, n]⟩
      simp only [Function.iterate_zero, id_eq, talInitState, List.mem_singleton] at hnd
      subst hnd; exact goodNodeInv_init x
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
      dsimp only; rw [Function.iterate_succ_apply']
      cases hfl : roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[k] (talInitState x)))
      · rcases hst_eq : (shrinkRound q C_nat)^[k] (talInitState x) with ⟨env, nCur, lCur, gds, bc⟩
        rw [hst_eq] at h1 h2 h3 h4 h5 h6 h7 hfl; dsimp only at h1 h2 h3 h4 h5 h6 h7; subst h1
        obtain ⟨a1, _, _, a4, a5, a6, a7, a8, a9, _⟩ :=
          shrinkRound_active_step hq hC hp nCur lCur bc gds h3 h4 h6 h7 hfl
        exact ⟨a1, a4, a5.trans ((Nat.div_le_self _ _).trans h3), a6, a7.trans h5, a8, a9⟩
      · rw [shrinkRound, ite_eq_left hfl]; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcore t
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  cases hfl : roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[t] (talInitState x)))
  · rcases hst_eq : (shrinkRound q C_nat)^[t] (talInitState x) with ⟨env, nCur, lCur, gds, bc⟩
    rw [hst_eq] at h1 h3 h4 h6 h7 hfl; dsimp only at h1 h3 h4 h6 h7; subst h1
    exact (shrinkRound_active_step hq hC hp nCur lCur bc gds h3 h4 h6 h7 hfl).2.2.2.2.2.2.2.2.2
  · simp [roundWork, hfl]

/-- Active-round geometric decay of `nCur` and `lCur` across `t` active iterations of
`shrinkRound q C_nat`. -/
private theorem shrinkRound_active_decay {q C_nat : ℕ} (hq : 1 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hp : TalParamsOK q C_nat x.1) (t : ℕ)
    (hall : ∀ s < t,
      roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[s] (talInitState x))) = false) :
    let n := x.1
    let l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
    let α : ℝ := (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ)
    let st := (shrinkRound q C_nat)^[t] (talInitState x)
    (2 * 2 ^ talA n) ^ t * st.nCur ≤ n ∧
    (2 : ℝ) ^ t * (n : ℝ) ≤ (5 * (2 ^ talA n : ℝ)) ^ t * (st.nCur : ℝ) ∧
    (st.lCur : ℝ) ≤ α ^ t * (l0 : ℝ) + 64 := by
  intro n l0 α
  change TalParamsOK q C_nat n at hp
  obtain ⟨_, _, _, _, hstop_ge200⟩ := hp.stop_bounds
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, talInitState, pow_zero, one_mul]
    exact ⟨le_rfl, le_rfl, by linarith⟩
  | succ t ih =>
    obtain ⟨b1, b2, b3⟩ := ih fun s hs => hall s (by omega)
    have hfl := hall t (Nat.lt_succ_self t)
    obtain ⟨h1, _, h3, h4, _, h6, h7, _⟩ := shrinkRound_iterate_inv hq x hC hp t
    dsimp only
    rw [Function.iterate_succ_apply']
    rcases hst_eq : (shrinkRound q C_nat)^[t] (talInitState x) with ⟨env, nCur, lCur, gds, bc⟩
    rw [hst_eq] at h1 h3 h4 h6 h7 hfl b1 b2 b3
    dsimp only at h1 h3 h4 h6 h7 b1 b2 b3
    subst h1
    obtain ⟨_, hn_eq, hl_eq, _, _, _, _, _, _, _⟩ :=
      shrinkRound_active_step hq hC hp nCur lCur bc gds h3 h4 h6 h7 hfl
    have hnCur_ge := (roundStopFlag_eq_false_iff.1 hfl).1
    dsimp only [roundHdr] at hnCur_ge
    rw [hn_eq, hl_eq]
    refine ⟨?_, ?_, ?_⟩
    · have hstep : (2 * 2 ^ talA n) * ((nCur - nCur / 10) / (2 * 2 ^ talA n)) ≤ nCur :=
        (Nat.mul_comm _ _ ▸ Nat.div_mul_le_self (nCur - nCur / 10) _).trans (Nat.sub_le _ _)
      calc (2 * 2 ^ talA n) ^ (t + 1) * ((nCur - nCur / 10) / (2 * 2 ^ talA n))
          = (2 * 2 ^ talA n) ^ t *
              ((2 * 2 ^ talA n) * ((nCur - nCur / 10) / (2 * 2 ^ talA n))) := by
              rw [pow_succ]
              ring
        _ ≤ (2 * 2 ^ talA n) ^ t * nCur := Nat.mul_le_mul_left _ hstep
        _ ≤ n := b1
    · have hstep_nat : 2 * nCur ≤ 5 * 2 ^ talA n * ((nCur - nCur / 10) / (2 * 2 ^ talA n)) := by
        have hlt := Nat.mul_lt_mul_of_pos_left
          (Nat.lt_mul_div_succ (nCur - nCur / 10) (by positivity : 0 < 2 * 2 ^ talA n))
          (by decide : 0 < 10)
        have h20 : 20 * 2 ^ talA n ≤ nCur :=
          calc 20 * 2 ^ talA n ≤ 1600 * 2 ^ talA n :=
                Nat.mul_le_mul_right _ (by decide)
            _ = 8 * 2 ^ talA n * 200 := by ring
            _ ≤ 8 * 2 ^ talA n * talStop q n := Nat.mul_le_mul_left _ hstop_ge200
            _ ≤ nCur := hnCur_ge
        have h2 : 10 * (2 * 2 ^ talA n * ((nCur - nCur / 10) / (2 * 2 ^ talA n) + 1)) =
            4 * (5 * 2 ^ talA n * ((nCur - nCur / 10) / (2 * 2 ^ talA n))) +
              20 * 2 ^ talA n := by ring
        omega
      have hstep_r : (2 : ℝ) * (nCur : ℝ) ≤
          (5 * (2 ^ talA n : ℝ)) * (((nCur - nCur / 10) / (2 * 2 ^ talA n) : ℕ) : ℝ) := by
        exact_mod_cast hstep_nat
      calc (2 : ℝ) ^ (t + 1) * (n : ℝ) = 2 * ((2 : ℝ) ^ t * (n : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (5 * (2 ^ talA n : ℝ)) ^ t * (2 * (nCur : ℝ)) := by linarith
        _ ≤ (5 * (2 ^ talA n : ℝ)) ^ t *
            ((5 * (2 ^ talA n : ℝ)) *
              (((nCur - nCur / 10) / (2 * 2 ^ talA n) : ℕ) : ℝ)) := by gcongr
        _ = (5 * (2 ^ talA n : ℝ)) ^ (t + 1) *
            (((nCur - nCur / 10) / (2 * 2 ^ talA n) : ℕ) : ℝ) := by rw [pow_succ]; ring
    · have hdiv_r : (((3 * C_nat * lCur) / 2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℕ) : ℝ) ≤
          (3 * (C_nat : ℝ) * (lCur : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) :=
        (le_div_iff₀ (by positivity)).2 (by exact_mod_cast Nat.div_mul_le_self _ _)
      have hstep_l :
          ((2 * roundBX q C_nat
            ⟨⟨n, buildMinNnfTable (2 * talK n) (n + 64)⟩, nCur, lCur⟩ : ℕ) : ℝ) ≤
          α * (lCur : ℝ) + 32 := by
        dsimp only [roundBX]
        push_cast
        have : 2 * ((3 * (C_nat : ℝ) * (lCur : ℝ)) /
            (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ)) = α * (lCur : ℝ) := by
          dsimp only [α]
          ring
        linarith
      calc ((2 * roundBX q C_nat
              ⟨⟨n, buildMinNnfTable (2 * talK n) (n + 64)⟩, nCur, lCur⟩ : ℕ) : ℝ)
          ≤ α * (lCur : ℝ) + 32 := hstep_l
        _ ≤ α * (α ^ t * (l0 : ℝ) + 64) + 32 := by gcongr
        _ = α ^ (t + 1) * (l0 : ℝ) + (64 * α + 32) := by rw [pow_succ]; ring
        _ ≤ α ^ (t + 1) * (l0 : ℝ) + 64 := by linarith [hp.halpha]

/-- At the first stopping round `T` of `shrinkRound q C_nat`, the surviving leaf-size bound
`lCur` is at most `Nat.nthRoot q (x.1 ^ (q - 10))`. -/
private theorem shrinkRound_halting_leaf_bound {q C_nat : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1) (T : ℕ)
    (hT_stop : roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[T] (talInitState x))) = true)
    (hT_min : ∀ s < T,
      roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[s] (talInitState x))) = false) :
    ((shrinkRound q C_nat)^[T] (talInitState x)).lCur ≤ Nat.nthRoot q (x.1 ^ (q - 10)) := by
  set n := x.1
  set l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
  set α : ℝ := (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ)
  set stT := (shrinkRound q C_nat)^[T] (talInitState x)
  obtain ⟨_, ha1, _, _, hstop_ge200⟩ := hp.stop_bounds
  have hinv := shrinkRound_iterate_inv (by omega) x hC hp T
  have hB := shrinkRound_active_decay (by omega) x hC hp T hT_min
  have hinv2 : talStop q n ≤ stT.nCur := hinv.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by cast_linarith [hp.hn16]
  have hnT_lt : stT.nCur < 8 * 2 ^ talA n * talStop q n := by
    dsimp only [roundStopFlag, roundHdr] at hT_stop
    rw [congrArg RoundEnv.n hinv.1] at hT_stop
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hT_stop
    exact hT_stop.resolve_right (by omega)
  have h84T : ((84 * C_nat : ℝ)) ^ T ≤ (n : ℝ) ^ ((1 : ℝ) / (4 * (q : ℝ))) := by
    have hnat : ((84 * C_nat) ^ T) ^ (4 * q) ≤ n :=
      calc ((84 * C_nat) ^ T) ^ (4 * q)
          ≤ ((2 ^ (talA n / (4 * q))) ^ T) ^ (4 * q) :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_left hp.h84C T) _
        _ = (2 ^ (4 * q * (talA n / (4 * q)))) ^ T := by
            rw [← pow_mul, ← pow_mul, ← pow_mul,
              show talA n / (4 * q) * (T * (4 * q)) = 4 * q * (talA n / (4 * q)) * T by ring]
        _ ≤ (2 ^ talA n) ^ T :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)) T
        _ ≤ n :=
            ((Nat.pow_le_pow_left (show 2 ^ talA n ≤ 2 * 2 ^ talA n by omega) T).trans
              (Nat.le_mul_of_pos_right _ (by omega : 0 < stT.nCur))).trans hB.1
    have h1 := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hnat : ((84 * (C_nat : ℝ)) ^ T) ^ (4 * q) ≤ (n : ℝ))
      (by positivity : (0 : ℝ) ≤ ((4 * q : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h1
    simpa [one_div] using h1
  have hl0_rpow : (l0 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) - 16 / (q : ℝ)) := by
    have hl0_le : l0 ≤ x.2.leafSize := by
      simp only [l0, formulaTokensToNnf_eq, simplifyNnfToks_eq, leafCountToks_nnfToTokens]
      exact (leafSize_nnfSimplify_le _).trans (leafSize_nnfOfDeMorgan x.2).le
    have h1 := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (Nat.pow_le_pow_left hl0_le q).trans hguard :
        (l0 : ℝ) ^ q ≤ (n : ℝ) ^ (3 * q - 16))
      (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega), ← Real.rpow_natCast,
      ← Real.rpow_mul hn_pos.le, Nat.cast_sub (by omega : 16 ≤ 3 * q), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ofNat] at h1
    exact h1.trans_eq (congrArg _ (by field_simp))
  set γ : ℝ := (2 : ℝ) - 1 / (2 * (q : ℝ))
  have hγ_nn : 0 ≤ γ :=
    sub_nonneg.2 (((div_le_one (by positivity)).2 (by cast_linarith)).trans (by norm_num))
  have hα_step : α ≤ (84 * (C_nat : ℝ)) * ((2 : ℝ) / (5 * (2 ^ talA n : ℝ))) ^ γ := by
    have h2e_ge := (two_pow_eShrink_bounds (q := q) (a := talA n) (by omega) ha1).1
    have h25 : (4 / 25 : ℝ) ≤ (2 / 5 : ℝ) ^ γ :=
      (by norm_num : (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ (2 : ℝ)) ▸
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (sub_le_self _ (by positivity))
    dsimp only [α]
    rw [← div_div, Real.div_rpow (by positivity) (by positivity), mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 6 * (C_nat : ℝ) * (2 ^ talA n : ℝ) ^ γ ≤
        12 * (C_nat : ℝ) * (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) := by
      dsimp only [γ]
      linarith [mul_le_mul_of_nonneg_left h2e_ge (by positivity : (0 : ℝ) ≤ 12 * C_nat)]
    have h2 : 12 * (C_nat : ℝ) ≤ 84 * (C_nat : ℝ) * (2 / 5 : ℝ) ^ γ := by
      linarith [mul_le_mul_of_nonneg_left h25 (by positivity : (0 : ℝ) ≤ 84 * C_nat)]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hαT : α ^ T ≤ (84 * (C_nat : ℝ)) ^ T * ((stT.nCur : ℝ) / (n : ℝ)) ^ γ :=
    calc α ^ T
        ≤ ((84 * (C_nat : ℝ)) * ((2 : ℝ) / (5 * (2 ^ talA n : ℝ))) ^ γ) ^ T := by gcongr
      _ = (84 * (C_nat : ℝ)) ^ T * (((2 : ℝ) / (5 * (2 ^ talA n : ℝ))) ^ T) ^ γ := by
          rw [mul_pow]; congr 1
          rw [← Real.rpow_natCast (_ ^ γ), ← Real.rpow_natCast _ T,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm γ (T : ℝ)]
      _ ≤ (84 * (C_nat : ℝ)) ^ T * ((stT.nCur : ℝ) / (n : ℝ)) ^ γ := by
          gcongr
          rw [div_pow, div_le_div_iff₀ (by positivity) hn_pos]
          exact hB.2.1.trans_eq (mul_comm _ _)
  have hquot : (stT.nCur : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / (4 * q) - 1) := by
    rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one hn_pos.ne']
    exact ((by exact_mod_cast hnT_lt.le : (stT.nCur : ℝ) ≤ _).trans hp.hstop_rpow).trans_eq
      (congrArg _ (by ring))
  have hexp_le : (1 : ℝ) / (4 * q) + ((9 : ℝ) / (4 * q) - 1) * γ + ((3 : ℝ) - 16 / q) ≤
      (1 : ℝ) - 10 / q - 3 / (4 * q) := by
    dsimp only [γ]; field_simp; nlinarith [show (0 : ℝ) < (q : ℝ) by positivity]
  have hprod_rpow : α ^ T * (l0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * (q : ℝ))) :=
    calc α ^ T * (l0 : ℝ)
        ≤ ((84 * (C_nat : ℝ)) ^ T * ((stT.nCur : ℝ) / (n : ℝ)) ^ γ) * (l0 : ℝ) := by gcongr
      _ ≤ ((n : ℝ) ^ ((1 : ℝ) / (4 * q)) * ((n : ℝ) ^ ((9 : ℝ) / (4 * q) - 1)) ^ γ) *
            (n : ℝ) ^ ((3 : ℝ) - 16 / q) := by gcongr
      _ = (n : ℝ) ^ ((1 : ℝ) / (4 * q) + ((9 : ℝ) / (4 * q) - 1) * γ + ((3 : ℝ) - 16 / q)) := by
            rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / q - 3 / (4 * q)) :=
            Real.rpow_le_rpow_of_exponent_le (by cast_linarith [hp.hn16]) hexp_le
  exact_mod_cast (by linarith [hB.2.2, hprod_rpow, hp.hmargin] :
    (stT.lCur : ℝ) ≤ (Nat.nthRoot q (n ^ (q - 10)) : ℝ))

/-- Full multi-round trajectory theorem for `shrinkRound q C_nat` on any subcubic formula
`x : Σ n, Formula signature n` with `TalParamsOK q C_nat x.1`. -/
theorem shrinkRound_trajectory {q C_nat : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1) :
    let n := x.1
    let initToks := simplifyNnfToks (formulaTokensToNnf x.2.tokens)
    let l0 := leafCountToks initToks
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let st : ℕ → RoundState := fun t => (shrinkRound q C_nat)^[t] (talInitState x)
    let T_max := Nat.log 2 (n + 4)
    let m := talM q n
    let bKey := (2 * (l0 + 64) + 1) * (2 * (n.size + 11) + 1) + 2
    (∀ t,
      (st t).env = ⟨n, table⟩ ∧
      talStop q n ≤ (st t).nCur ∧ (st t).nCur ≤ n ∧
      (st t).lCur ≤ l0 + 64 ∧
      (st t).bad + ((st t).good.map fun p => satCountOnVars p.vars p.toks).sum =
        satCountOnVars (List.range n) initToks ∧
      (∀ nd ∈ (st t).good, GoodNodeInv n (st t).nCur (st t).lCur nd) ∧
      (st t).good.length ≤ 2 ^ (n - (st t).nCur) ∧
      roundWork q C_nat (st t) ≤ 2 * 2 ^ (n - m)) ∧
    ((st T_max).lCur ≤ Nat.nthRoot q (n ^ (q - 10)) ∧
      (talFinalUniq m bKey (st T_max)).length * 2 ^ m ≤ 2 ^ (n - m)) := by
  intro n initToks l0 table st T_max m bKey
  change TalParamsOK q C_nat n at hp
  obtain ⟨_, ha1, _, hm_le_stop, hstop_ge200⟩ := hp.stop_bounds
  have hpartA := fun t => shrinkRound_iterate_inv (by omega) x hC hp t
  have hex_stop : ∃ T ≤ T_max, roundStopFlag q (roundHdr (st T)) = true := by
    by_contra hno; push Not at hno
    have h1 := (shrinkRound_active_decay (by omega) x hC hp T_max fun s hs =>
      Bool.eq_false_iff.2 (hno s hs.le)).1
    have h2 : 1 ≤ (st T_max).nCur := by
      have hstop : talStop q n ≤ (st T_max).nCur := (hpartA T_max).2.1
      omega
    have h4 : 4 ≤ 2 * 2 ^ talA n := by have : 2 ≤ 2 ^ talA n := Nat.le_self_pow (by omega) 2; omega
    have hpow : 4 ^ T_max ≤ n :=
      ((Nat.mul_one _).symm.trans_le (Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) h2)).trans h1
    have hlt : n + 4 < 2 ^ (T_max + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 4)
    have h2T : 4 ≤ 2 ^ T_max :=
      show 2 ^ 2 ≤ 2 ^ T_max from
        Nat.pow_le_pow_right (by decide) (Nat.le_log_of_pow_le one_lt_two (Nat.le_add_left 4 n))
    have hsq : 4 ^ T_max = 2 ^ T_max * 2 ^ T_max := by rw [← Nat.mul_pow]
    rw [pow_succ] at hlt; nlinarith only [hpow, hlt, h2T, hsq]
  classical
  let T := Nat.find hex_stop
  have hT_le : T ≤ T_max := (Nat.find_spec hex_stop).1
  have hT_stop : roundStopFlag q (roundHdr (st T)) = true := (Nat.find_spec hex_stop).2
  have hT_min : ∀ s < T, roundStopFlag q (roundHdr (st s)) = false := fun s hs =>
    Bool.eq_false_iff.2 fun ht => Nat.find_min hex_stop hs ⟨hs.le.trans hT_le, ht⟩
  have hst_frozen : ∀ k, st (T + k) = st T := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, show st (T + k + 1) = shrinkRound q C_nat (st (T + k)) from
        Function.iterate_succ_apply' .., ih, shrinkRound, ite_eq_left hT_stop]
  have hst_Tmax : st T_max = st T := by rw [← Nat.add_sub_of_le hT_le, hst_frozen]
  have hlT_le : (st T_max).lCur ≤ Nat.nthRoot q (n ^ (q - 10)) :=
    hst_Tmax ▸ shrinkRound_halting_leaf_bound hq x hC hguard hp T hT_stop hT_min
  refine ⟨hpartA, hlT_le, ?_⟩
  obtain ⟨_, hstopT, _, hlT_64, _, hgoodT, _, _⟩ := hpartA T_max
  have hbKey_gt : (2 * (st T_max).lCur + 1) * (2 * (m.size + 11) + 1) < bKey := by
    have hm_sz : m.size ≤ n.size :=
      Nat.size_le_size ((Nat.le_mul_of_pos_left m (by decide)).trans hp.hm_le_half)
    have hlT_64' : (st T_max).lCur ≤ l0 + 64 := hlT_64
    have h1 := Nat.mul_le_mul (show 2 * (st T_max).lCur + 1 ≤ 2 * (l0 + 64) + 1 by omega)
      (show 2 * (m.size + 11) + 1 ≤ 2 * (n.size + 11) + 1 by omega)
    dsimp only [bKey]
    omega
  calc (talFinalUniq m bKey (st T_max)).length * 2 ^ m
      ≤ (2 * m + 5) ^ (2 * (st T_max).lCur + 1) * 2 ^ m :=
        Nat.mul_le_mul_right _
          (talFinalUniq_length_le (hm_le_stop.trans hstopT) hgoodT hbKey_gt)
    _ ≤ (2 * m + 5) ^ (2 * Nat.nthRoot q (n ^ (q - 10)) + 1) * 2 ^ m := by gcongr
    _ ≤ 2 ^ (n - m) := hp.hdedup

private theorem satCountOnVars_init_eq (x : Σ n, Formula signature n) :
    satCountOnVars (List.range x.1) (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) =
      #{a : BitString x.1 | x.2.eval interpretation a = true} := by
  rw [formulaTokensToNnf_eq, simplifyNnfToks_eq]
  have h1 := two_pow_mul_satCountOnVars (List.range x.1) (nnfSimplify (nnfOfDeMorgan x.2))
    List.nodup_range (fun u hu => List.mem_range.1 hu) (fun i _ => List.mem_range.2 i.isLt)
  simp only [List.length_range, Nat.sub_self, pow_zero, one_mul] at h1
  rw [h1]; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_nnfSimplify, eval_nnfOfDeMorgan]

/-- Exact correctness of `talSharpSAT` on all formulas satisfying
`x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)`. -/
theorem talSharpSAT_eq_satCount {q C_nat N₀ : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : N₀ ≤ x.1 → TalParamsOK q C_nat x.1)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)) :
    talSharpSAT q C_nat N₀ x = #{a : BitString x.1 | x.2.eval interpretation a = true} := by
  unfold talSharpSAT
  have hgb : talGuardBool q x = true := (talGuardBool_eq_leafSize q x).2 ⟨hq, hguard⟩
  rw [hgb]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hlt
  · rw [bruteForceWeighted_eq x.1 _ fun q hq' => by
      simp only [List.mem_singleton] at hq'
      subst hq'
      simp]
    simpa using satCountOnVars_init_eq x
  · have hp := hN₀ (by omega)
    obtain ⟨_, hstopT, _, _, hsumT, hgoodT, _, _⟩ :=
      (shrinkRound_trajectory hq x hC hguard hp).1 (Nat.log 2 (x.1 + 4))
    rw [talFinalStage_eq (hp.stop_bounds.2.2.2.1.trans hstopT) hgoodT, hsumT,
      satCountOnVars_init_eq]

/-- Upper bound `talSharpSAT q C_nat N₀ x ≤ 2 ^ x.1` on every instance `x` (including unguarded
inputs where `talSharpSAT` returns `0`). -/
theorem talSharpSAT_le_two_pow {q C_nat N₀ : ℕ}
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : N₀ ≤ x.1 → TalParamsOK q C_nat x.1) :
    talSharpSAT q C_nat N₀ x ≤ 2 ^ x.1 := by
  by_cases hg : talGuardBool q x = true
  · obtain ⟨hq, hguard⟩ := (talGuardBool_eq_leafSize q x).1 hg
    rw [talSharpSAT_eq_satCount hq x hC hN₀ hguard]
    exact (Finset.card_le_univ _).trans_eq (by simp [BitString])
  · unfold talSharpSAT
    rw [Bool.eq_false_iff.2 hg]
    simp

private theorem length_encFormulaNode_of_good {n nCur lCur : ℕ} {nd : FormulaNode}
    (h : GoodNodeInv n nCur lCur nd) :
    (encFormulaNode nd).length ≤ 64 * (n + lCur + 2) ^ 2 := by
  obtain ⟨H, htok, hcf, hHL, hlen, hnd, hlt, _⟩ := h
  have hv_enc : (encList encNat nd.vars).length ≤ nCur * (2 * n.size + 1) := by
    refine (length_encList_le encNat nd.vars (b := n.size) fun u hu => ?_).trans
      (by rw [hlen])
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size (hlt u hu).le
  have htok_len : nd.toks.length ≤ 2 * lCur + 1 :=
    (htok ▸ length_nnfToTokens_le_two_mul_add_one hcf).trans (by omega)
  have ht_enc : (encNnfToks nd.toks).length ≤ (2 * lCur + 1) * (2 * (n.size + 11) + 1) :=
    (length_encList_le encNnfTok nd.toks (b := n.size + 11) fun t ht =>
      length_encNnfTok_le_of_valid <| by
        rcases mem_nnfToTokens_valid H (htok ▸ ht) with ⟨i, _, h0 | h1, hvi⟩ | h
        · exact Or.inl ⟨h0, hvi ▸ i.isLt⟩
        · exact Or.inr (Or.inl ⟨h1, hvi ▸ i.isLt⟩)
        · exact Or.inr (Or.inr h)).trans (Nat.mul_le_mul_right _ htok_len)
  have hnCur_le : nCur ≤ n := hlen ▸
    (card_decodeFinEquiv (e := Equiv.refl (Fin n)) hnd hlt).symm.trans_le
      ((card_le_univ _).trans_eq (Fintype.card_fin n))
  have hns : n.size ≤ n := Nat.size_le_self n
  rw [encFormulaNode_apply, encFormulaNodeFields, length_encProd]
  nlinarith only [hv_enc, ht_enc, hnCur_le, hns]

private theorem mul_listMax_le {α : Type} (c : ℕ) (f : α → ℕ) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, c * f a ≤ B) : c * listMax f l ≤ B := by
  induction l with
  | nil => simp [listMax]
  | cons a xs ih =>
    simpa only [listMax, List.map_cons, List.foldr_cons, Nat.mul_max_mul_left] using
      max_le (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem leafCountToks_init_le_length_encDeMorganFormula (x : Σ n, Formula signature n) :
    leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ≤
      (encDeMorganFormula x).length := by
  rw [formulaTokensToNnf_eq, simplifyNnfToks_eq, leafCountToks_nnfToTokens]
  have := (le_length_encDeMorganFormula x).2
  exact ((leafSize_nnfSimplify_le _).trans (leafSize_nnfOfDeMorgan x.2).le).trans (by omega)

private theorem length_encList_buildMinNnfTable_le (x : Σ n, Formula signature n) :
    (encList encMinNnfEntry (buildMinNnfTable (2 * talK x.1) (x.1 + 64))).length ≤
      300000 * ((encDeMorganFormula x).length + 1) ^ 3 := by
  set L := (encDeMorganFormula x).length
  set v := 2 * talK x.1
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have h2v_le : 2 ^ v ≤ x.1 + 4 := two_pow_two_mul_talK_le x.1
  have hv_le : v ≤ x.1 + 4 := (Nat.lt_two_pow_self (n := v)).le.trans h2v_le
  obtain ⟨htab_len, htab_mem⟩ := buildMinNnfTable_spec v (x.1 + 64)
  have hentry : ∀ e ∈ buildMinNnfTable v (x.1 + 64),
      (encMinNnfEntry e).length ≤ 310 * (L + 1) ^ 2 := fun e he => by
    obtain ⟨G, htok, htt, hlsz, hGv, hcf⟩ := htab_mem e he
    have htt_len : e.tt.length ≤ L + 4 := by
      rw [htt, length_nnfTruthTable]
      omega
    have htok_len : e.toks.length ≤ 2 * v + 1 :=
      (htok ▸ length_nnfToTokens_le_two_mul_add_one hcf).trans (by omega)
    have htok_enc : (encNnfToks e.toks).length ≤ 279 * (L + 1) ^ 2 := by
      have h1 := (length_encList_le encNnfTok e.toks (b := v + 11) fun t ht =>
        (length_encNnfTok_le_of_valid <| by
          rcases mem_nnfToTokens_valid G (htok ▸ ht) with ⟨i, _, h0 | h1, hvi⟩ | h
          · exact Or.inl ⟨h0, hvi ▸ i.isLt⟩
          · exact Or.inr (Or.inl ⟨h1, hvi ▸ i.isLt⟩)
          · exact Or.inr (Or.inr h)).trans (by have := Nat.size_le_self v; omega)).trans
        (Nat.mul_le_mul_right _ htok_len)
      have h2 := Nat.mul_le_mul (show 2 * v + 1 ≤ 9 * (L + 1) by omega)
        (show 2 * (v + 11) + 1 ≤ 31 * (L + 1) by omega)
      nlinarith only [h1, h2]
    have hraw : (encMinNnfEntry e).length ≤
        4 * e.tt.length + 2 * e.leafSz + (encNnfToks e.toks).length + 4 := by
      enc_len [encMinNnfEntry_apply, encMinNnfEntryFields]
    have hL1 : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
    nlinarith only [hraw, htt_len, hlsz, hGv, hv_le, hn_le_L, htok_enc, hL1]
  have hlist := (length_encList_le encMinNnfEntry _ (b := 310 * (L + 1) ^ 2) hentry).trans
    (Nat.mul_le_mul_right _ htab_len)
  have hsq : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hmul := Nat.mul_le_mul (show x.1 + 64 ≤ 64 * (L + 1) by omega)
    (show 2 * (310 * (L + 1) ^ 2) + 1 ≤ 621 * (L + 1) ^ 2 by omega)
  have hring : (64 * (L + 1)) * (621 * (L + 1) ^ 2) = 39744 * (L + 1) ^ 3 := by ring
  nlinarith only [hlist, hmul, hring]

private theorem bKey_le (x : Σ n, Formula signature n) :
    (2 * (leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64) + 1) *
      (2 * (x.1.size + 11) + 1) + 2 ≤ 4000 * ((encDeMorganFormula x).length + 1) ^ 2 := by
  have hn_le_L := (le_length_encDeMorganFormula x).1
  have hl0_le_L := leafCountToks_init_le_length_encDeMorganFormula x
  have hns := Nat.size_le_self x.1
  set L := (encDeMorganFormula x).length
  have h1 := Nat.mul_le_mul
    (show 2 * (leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64) + 1 ≤
      130 * (L + 1) by omega)
    (show 2 * (x.1.size + 11) + 1 ≤ 24 * (L + 1) by omega)
  have hsq : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith only [h1, hsq]

private theorem talPoly_mul_pow_le {L E e X d : ℕ} (he : 3 * E + 1 ≤ e) (hd : d ≤ E)
    (hX : X ≤ 30000000 * (L + 1) ^ 3) :
    (L + 1) * X ^ d ≤ 30000000 ^ E * (L + 1) ^ e := by
  have h1 := Nat.pow_le_pow_left hX d
  rw [Nat.mul_pow, ← pow_mul] at h1
  have h2 : X ^ d ≤ 30000000 ^ E * (L + 1) ^ (3 * E) :=
    h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left 3 hd)))
  calc (L + 1) * X ^ d ≤ (L + 1) * (30000000 ^ E * (L + 1) ^ (3 * E)) :=
        Nat.mul_le_mul_left _ h2
    _ = 30000000 ^ E * (L + 1) ^ (3 * E + 1) := by rw [pow_succ]; ring
    _ ≤ 30000000 ^ E * (L + 1) ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) he)

private theorem talPoly_mul_pow_le_P {q n L E e K X d : ℕ} (he : 3 * E + 1 ≤ e)
    (hd : d ≤ E) (hK : 30000000 ^ E ≤ K) (hX : X ≤ 30000000 * (L + 1) ^ 3) :
    (L + 1) * X ^ d ≤ K * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ e) :=
  (talPoly_mul_pow_le he hd hX).trans <|
    (Nat.mul_le_mul_right _ hK).trans
      (Nat.mul_le_mul_left K (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))

private theorem two_pow_sub_talM_le {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) :
    2 ^ (n - talM q n) ≤ 2 ^ (n - Nat.nthRoot q n) := by
  have hroot : Nat.nthRoot q n ≤ talM q n := by
    unfold talM
    exact (Nat.mul_one _).symm.trans_le ((Nat.mul_le_mul_left _ hp.hm1).trans_eq (sq _).symm)
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem talExpPoly_mul_pow_le {q C_nat n L E e K A d : ℕ}
    (hp : TalParamsOK q C_nat n) (hd : d ≤ E) (he : 3 * E + 1 ≤ e)
    (hK : 30000000 ^ E ≤ K) (hA : A ≤ 30000000 * (L + 1) ^ 3) :
    (L + 1) * ((2 ^ (n - talM q n) + 1) * A ^ d) ≤
      2 * (K * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ e)) := by
  have h2m := two_pow_sub_talM_le hp
  have h2pos : 1 ≤ 2 ^ (n - Nat.nthRoot q n) := Nat.one_le_two_pow
  calc (L + 1) * ((2 ^ (n - talM q n) + 1) * A ^ d)
      = (2 ^ (n - talM q n) + 1) * ((L + 1) * A ^ d) := by ring
    _ ≤ (2 * 2 ^ (n - Nat.nthRoot q n)) * (30000000 ^ E * (L + 1) ^ e) :=
        Nat.mul_le_mul (by omega) (talPoly_mul_pow_le he hd hA)
    _ = 2 * (30000000 ^ E * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ e)) := by ring
    _ ≤ 2 * (K * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ e)) := by gcongr

private theorem talIter_node_bounds {q C_nat : ℕ} (hq : 1 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hp : TalParamsOK q C_nat x.1) (k : ℕ) :
    (encRoundHdr (roundHdr ((shrinkRound q C_nat)^[k] (talInitState x)))).length ≤
      5 * (300000 * ((encDeMorganFormula x).length + 1) ^ 3) ∧
    listMax (fun r => (encFormulaNode r).length) ((shrinkRound q C_nat)^[k] (talInitState x)).good ≤
      300000 * ((encDeMorganFormula x).length + 1) ^ 3 ∧
    ((shrinkRound q C_nat)^[k] (talInitState x)).good.length ≤ 2 ^ (x.1 - talM q x.1) ∧
    ((shrinkRound q C_nat)^[k] (talInitState x)).good.length.size ≤
      (encDeMorganFormula x).length + 1 ∧
    (encNat ((shrinkRound q C_nat)^[k] (talInitState x)).bad).length ≤
      (encDeMorganFormula x).length + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := shrinkRound_iterate_inv hq x hC hp k
  have hn_le_L : x.1 ≤ (encDeMorganFormula x).length := (le_length_encDeMorganFormula x).1
  have hl0_le_L := leafCountToks_init_le_length_encDeMorganFormula x
  have htab := length_encList_buildMinNnfTable_le x
  set L := (encDeMorganFormula x).length
  set stk := (shrinkRound q C_nat)^[k] (talInitState x)
  have hL1_3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hstk_hdr : (encRoundHdr (roundHdr stk)).length ≤ 5 * (300000 * (L + 1) ^ 3) := by
    have hbase : 6 * x.1 +
        2 * (leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64) + 10 ≤
        300000 * (L + 1) ^ 3 := by omega
    enc_len [encRoundHdr_apply, encRoundHdrFields, encRoundEnv_apply, encRoundEnvFields,
      roundHdr, h1]
  have hstk_max : listMax (fun r => (encFormulaNode r).length) stk.good ≤
      300000 * (L + 1) ^ 3 :=
    listMax_le fun nd hnd => (length_encFormulaNode_of_good (h6 nd hnd)).trans <|
      calc 64 * (x.1 + stk.lCur + 2) ^ 2
          ≤ 64 * (66 * (L + 1)) ^ 2 := by gcongr; omega
        _ = 278784 * (L + 1) ^ 2 := by ring
        _ ≤ 300000 * (L + 1) ^ 3 :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  have hstk_len2m : stk.good.length ≤ 2 ^ (x.1 - talM q x.1) :=
    h7.trans (Nat.pow_le_pow_right (by decide) (by have := hp.stop_bounds.2.2.2.1; omega))
  have hstk_sz : stk.good.length.size ≤ L + 1 :=
    Nat.size_le.2 (hstk_len2m.trans_lt
      (Nat.pow_lt_pow_right one_lt_two (show x.1 - talM q x.1 < L + 1 by omega)))
  have hstk_bad : (encNat stk.bad).length ≤ L + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hsat_le : satCountOnVars (List.range x.1)
        (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ≤ 2 ^ x.1 := by
      rw [satCountOnVars_init_eq]
      exact (Finset.card_le_univ _).trans_eq (by simp [BitString])
    exact (Nat.size_le.2 (((by omega : stk.bad ≤ _).trans hsat_le).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))).trans (by omega)
  exact ⟨hstk_hdr, hstk_max, hstk_len2m, hstk_sz, hstk_bad⟩

/-- Per-iteration encoding-length and `talSrCost` domination bounds along
`(shrinkRound q C_nat)^[k]` starting from `talInitState x`. -/
private theorem talSrCost_iterate_bounds {q C_nat : ℕ} (hq : 1 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hp : TalParamsOK q C_nat x.1)
    {E e K dSR : ℕ} (hE : 1 ≤ E) (hdSR : dSR ≤ E)
    (he : 3 * E + 1 ≤ e) (hK : 30000000 ^ E ≤ K) (k : ℕ) :
    ((encDeMorganFormula x).length + 1) *
      (encRoundState ((shrinkRound q C_nat)^[k] (talInitState x))).length ≤
      16 * (K * (2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)) ∧
    ((encDeMorganFormula x).length + 1) *
      talSrCost q C_nat dSR ((shrinkRound q C_nat)^[k] (talInitState x)) ≤
      24 * (K * (2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)) := by
  obtain ⟨hstk_hdr, hstk_max, hstk_len2m, hstk_sz, hstk_bad⟩ :=
    talIter_node_bounds hq x hC hp k
  have h8 : roundWork q C_nat ((shrinkRound q C_nat)^[k] (talInitState x)) ≤
      2 * 2 ^ (x.1 - talM q x.1) := (shrinkRound_iterate_inv hq x hC hp k).2.2.2.2.2.2.2
  set L := (encDeMorganFormula x).length
  set P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
  set stk := (shrinkRound q C_nat)^[k] (talInitState x)
  have hL1_3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hpowP_L : ∀ {X : ℕ}, X ≤ 30000000 * (L + 1) ^ 3 → (L + 1) * X ≤ P := fun hX => by
    simpa only [pow_one] using talPoly_mul_pow_le_P he hE hK hX
  have hbig_arg : (encRoundHdr (roundHdr stk)).length +
      listMax (fun r => (encFormulaNode r).length) stk.good +
      stk.good.length.size + (encNat stk.bad).length + 1 ≤ 30000000 * (L + 1) ^ 3 := by omega
  have hstk_enc_L : (L + 1) * (encRoundState stk).length ≤ 16 * P := by
    have hgood_enc : (L + 1) * (encList encFormulaNode stk.good).length ≤ 2 * P := by
      have h1' := (length_encList_le encFormulaNode stk.good (b := 300000 * (L + 1) ^ 3)
        fun nd hnd =>
          (le_listMax (f := fun r => (encFormulaNode r).length) hnd).trans hstk_max).trans
        (Nat.mul_le_mul_right _ hstk_len2m)
      have h3' := talExpPoly_mul_pow_le hp hE he hK
        (show 2 * (300000 * (L + 1) ^ 3) + 1 ≤ 30000000 * (L + 1) ^ 3 by
          have : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          omega)
      rw [pow_one] at h3'
      exact (Nat.mul_le_mul_left (L + 1)
        (h1'.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))).trans h3'
    have hhdr_L : (L + 1) * (encRoundHdr (roundHdr stk)).length ≤ P := hpowP_L (by omega)
    have hbad_L : (L + 1) * ((encNat stk.bad).length + 4) ≤ P := hpowP_L (by omega)
    have hst_le : (encRoundState stk).length ≤
        4 * (encRoundHdr (roundHdr stk)).length + 2 * (encList encFormulaNode stk.good).length +
          ((encNat stk.bad).length + 4) := by
      enc_len [encRoundState_apply, encRoundStateFields, encRoundHdr_apply, encRoundHdrFields,
        roundHdr, -encUnary_apply]
    nlinarith
  refine ⟨hstk_enc_L, ?_⟩
  dsimp only [talSrCost]
  have hpart : (L + 1) * ((2 ^ (x.1 - talM q x.1) + 1) *
      ((encRoundHdr (roundHdr stk)).length +
        listMax (fun r => (encFormulaNode r).length) stk.good +
        stk.good.length.size + (encNat stk.bad).length + 1) ^ dSR) ≤ 2 * P :=
    talExpPoly_mul_pow_le hp hdSR he hK hbig_arg
  have hmul : (L + 1) * ((roundWork q C_nat stk + 1) *
      ((encRoundHdr (roundHdr stk)).length +
        listMax (fun r => (encFormulaNode r).length) stk.good +
        stk.good.length.size + (encNat stk.bad).length + 1) ^ dSR) ≤ 6 * P :=
    (Nat.mul_le_mul_left (L + 1) (Nat.mul_le_mul_right _ (by omega :
      roundWork q C_nat stk + 1 ≤ 3 * (2 ^ (x.1 - talM q x.1) + 1)))).trans (by linarith)
  rw [Nat.mul_add]
  omega

/-- Final-stage work domination bound for `talFinalUniq` at round `T_max = Nat.log 2 (x.1 + 4)`. -/
private theorem talFinalStage_work_bound {q C_nat : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1)
    {E e K dFin : ℕ} (hdFin : dFin ≤ E)
    (he : 3 * E + 1 ≤ e) (hK : 30000000 ^ E ≤ K) :
    let L := (encDeMorganFormula x).length
    let P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
    let stT := (shrinkRound q C_nat)^[Nat.log 2 (x.1 + 4)] (talInitState x)
    let m := talM q x.1
    let l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
    let bKey := (2 * (l0 + 64) + 1) * (2 * (x.1.size + 11) + 1) + 2
    (stT.good.length * 2 ^ (stT.nCur - m) + (talFinalUniq m bKey stT).length * 2 ^ m + 1) *
      (m + bKey + stT.nCur + stT.good.length.size +
        listMax (fun r => (encFormulaNode r).length) stT.good +
        (encNat stT.bad).length + 1) ^ dFin ≤ 10 * P := by
  dsimp only
  obtain ⟨hA_raw, _, hU_le⟩ := shrinkRound_trajectory hq x hC hguard hp
  obtain ⟨_, hstopT, hnT_le, _, _, _, hlenT, _⟩ := hA_raw (Nat.log 2 (x.1 + 4))
  obtain ⟨_, hmaxT, _, hszT, hbadT⟩ :=
    talIter_node_bounds (by omega) x hC hp (Nat.log 2 (x.1 + 4))
  have hn_le_L : x.1 ≤ (encDeMorganFormula x).length := (le_length_encDeMorganFormula x).1
  dsimp only at hstopT hnT_le hlenT hU_le
  set L := (encDeMorganFormula x).length
  set P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
  set stT := (shrinkRound q C_nat)^[Nat.log 2 (x.1 + 4)] (talInitState x)
  set m := talM q x.1
  set l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
  set bKey := (2 * (l0 + 64) + 1) * (2 * (x.1.size + 11) + 1) + 2
  have hL1_3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hm_le_nT : m ≤ stT.nCur := hp.stop_bounds.2.2.2.1.trans hstopT
  have hL_2m : stT.good.length * 2 ^ (stT.nCur - m) ≤ 2 ^ (x.1 - m) :=
    (Nat.mul_le_mul_right _ hlenT).trans_eq (by rw [← pow_add]; congr 1; omega)
  have hbKey_le : bKey ≤ 4000 * (L + 1) ^ 3 :=
    (bKey_le x).trans (Nat.mul_le_mul_left 4000 (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
  have harg_fin : m + bKey + stT.nCur + stT.good.length.size +
      listMax (fun r => (encFormulaNode r).length) stT.good +
      (encNat stT.bad).length + 1 ≤ 30000000 * (L + 1) ^ 3 := by
    have hm_le_L : m ≤ L := by have := hp.hm_le_half; omega
    omega
  have hpart : (2 ^ (x.1 - m) + 1) * (m + bKey + stT.nCur + stT.good.length.size +
      listMax (fun r => (encFormulaNode r).length) stT.good +
      (encNat stT.bad).length + 1) ^ dFin ≤ 2 * P :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans
      (talExpPoly_mul_pow_le hp hdFin he hK harg_fin)
  exact (Nat.mul_le_mul_right _ (by omega : _ ≤ 2 * (2 ^ (x.1 - m) + 1))).trans <|
    (Nat.mul_assoc ..).trans_le ((Nat.mul_le_mul_left 2 hpart).trans (by omega))

/-- Arithmetic domination bounds for every branch of `talSharpSAT q C_nat N₀`. -/
theorem talSharpSAT_branch_bounds {q C_nat N₀ : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : N₀ ≤ x.1 → TalParamsOK q C_nat x.1)
    {dG dSm dSmIn dBF dTmax dSt0 dSR dFP dFin : ℕ} :
    let E := dG + dSm + dSmIn + dBF + dTmax + dSt0 + dSR + dFP + dFin + 4
    let e := 3 * E + 3
    let K := 30000000 ^ E * 2 ^ N₀ + 100
    let L := (encDeMorganFormula x).length
    let P := K * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e)
    let Riter := listMax
      (fun k => talSrCost q C_nat dSR ((shrinkRound q C_nat)^[k] (talInitState x)))
      (List.range (Nat.log 2 (x.1 + 4) + 1))
    let Biter := listMax
      (fun k => (encRoundState ((shrinkRound q C_nat)^[k] (talInitState x))).length)
      (List.range (Nat.log 2 (x.1 + 4) + 1))
    (L + 1) ^ dG ≤ P ∧
    L ≤ P ∧
    (L + 1) ^ dSm ≤ P ∧
    (x.1 < N₀ →
      (L + 1) ^ dSmIn ≤ P ∧
      (encProd encNat (encList encWeightedNode)
        (x.1, [⟨List.range x.1,
          simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩])).length ≤ P ∧
      (x.1 + 1) * (1 * 2 ^ x.1 + 1) *
        (x.1 + (1 : ℕ).size + listMax (fun q => (encWeightedNode q).length)
          [⟨List.range x.1,
            simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩] + 1) ^ dBF ≤ P) ∧
    (x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16) → N₀ ≤ x.1 →
      let stT := (shrinkRound q C_nat)^[Nat.log 2 (x.1 + 4)] (talInitState x)
      let m := talM q x.1
      let l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
      let bKey := (2 * (l0 + 64) + 1) * (2 * (x.1.size + 11) + 1) + 2
      (L + 1) ^ dFP ≤ P ∧
      (L + 1) ^ dTmax ≤ P ∧
      (L + 1) ^ dSt0 ≤ P ∧
      (Nat.log 2 (x.1 + 4) + 1) * (Riter + Biter +
        ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2) ≤ 60 * P ∧
      (encFinalIn ⟨m, bKey, stT⟩).length ≤ 30 * P ∧
      (stT.good.length * 2 ^ (stT.nCur - m) +
        (talFinalUniq m bKey stT).length * 2 ^ m + 1) *
        (m + bKey + stT.nCur + stT.good.length.size +
          listMax (fun r => (encFormulaNode r).length) stT.good +
          (encNat stT.bad).length + 1) ^ dFin ≤ 10 * P) := by
  intro E e K L P Riter Biter
  have hn_le_L : x.1 ≤ L := (le_length_encDeMorganFormula x).1
  have hE4 : 4 ≤ E := by dsimp only [E]; omega
  have hK_ge : 30000000 ^ E ≤ K :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos N₀)).trans (Nat.le_add_right _ _)
  have hL1_3 : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have hL2_3 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have he_ge : 3 * E + 1 ≤ e := by dsimp only [e]; omega
  have hpowP_L : ∀ {X d : ℕ}, d ≤ E → X ≤ 30000000 * (L + 1) ^ 3 → (L + 1) * X ^ d ≤ P :=
    fun hd hX => talPoly_mul_pow_le_P he_ge hd hK_ge hX
  have hpowP0 : ∀ {X d : ℕ}, d ≤ E → X ≤ 30000000 * (L + 1) ^ 3 → X ^ d ≤ P :=
    fun hd hX => (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (hpowP_L hd hX)
  have hL_pow : ∀ d ≤ E, (L + 1) ^ d ≤ P := fun d hd =>
    hpowP0 hd (by omega)
  refine ⟨hL_pow dG (by dsimp only [E]; omega),
    (Nat.le_succ L).trans (by simpa only [pow_one] using hL_pow 1 (by omega)),
    hL_pow dSm (by dsimp only [E]; omega), ?_, ?_⟩
  · intro hlt
    set smNode : WeightedNode :=
      ⟨List.range x.1, simplifyNnfToks (formulaTokensToNnf x.2.tokens), 1⟩
    have hsm_le : (encProd encNat (encList encWeightedNode) (x.1, [smNode])).length ≤
        300000 * (L + 1) ^ 3 := by
      have hl0_le_L := leafCountToks_init_le_length_encDeMorganFormula x
      have hns := Nat.size_le_self x.1
      have hfn : (encFormulaNode ⟨smNode.vars, smNode.toks⟩).length ≤ 256 * (L + 1) ^ 2 :=
        (length_encFormulaNode_of_good (goodNodeInv_init x)).trans <|
          (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (show x.1 + _ + 2 ≤ 2 * (L + 1) by omega)
            2)).trans_eq (by ring)
      enc_len [smNode, encWeightedNode_apply, encWeightedNodeFields,
        encFormulaNode_apply, encFormulaNodeFields, encNat_apply, Nat.size_eq_bits_len,
        Nat.size_one] at hfn ⊢
    have hlm_le : listMax (fun q => (encWeightedNode q).length) [smNode] ≤
        300000 * (L + 1) ^ 3 :=
      (listMax_le fun q hq => List.mem_singleton.1 hq ▸ by enc_len).trans hsm_le
    set argBF := x.1 + (1 : ℕ).size + listMax (fun q => (encWeightedNode q).length) [smNode] + 1
    have harg : argBF ≤ 30000000 * (L + 1) ^ 3 := by
      dsimp only [argBF]
      rw [Nat.size_one]
      omega
    have h2x_tight : 1 * 2 ^ x.1 + 1 ≤ 2 ^ N₀ := by
      have h1 : 2 ^ (x.1 + 1) ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by decide) hlt
      rw [pow_succ] at h1
      have := Nat.one_le_two_pow (n := x.1)
      omega
    refine ⟨hL_pow dSmIn (by dsimp only [E]; omega),
      by simpa only [pow_one] using hpowP0 (show 1 ≤ E by omega) (by omega), ?_⟩
    calc (x.1 + 1) * (1 * 2 ^ x.1 + 1) * argBF ^ dBF
        = (1 * 2 ^ x.1 + 1) * ((x.1 + 1) * argBF ^ dBF) := by ring
      _ ≤ 2 ^ N₀ * ((L + 1) * argBF ^ dBF) :=
          Nat.mul_le_mul h2x_tight (Nat.mul_le_mul_right _ (by omega))
      _ ≤ 2 ^ N₀ * (30000000 ^ E * (L + 1) ^ e) :=
          Nat.mul_le_mul_left _ (talPoly_mul_pow_le he_ge (by dsimp only [E]; omega) harg)
      _ = (30000000 ^ E * 2 ^ N₀) * (L + 1) ^ e := by ring
      _ ≤ P := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
  · intro hguard hn_ge stT m l0 bKey
    have hp := hN₀ hn_ge
    have hstep_k := fun k => talSrCost_iterate_bounds (dSR := dSR) (by omega) x hC hp
      (by omega) (by dsimp only [E]; omega) he_ge hK_ge k
    have hlog_le_L : Nat.log 2 (x.1 + 4) + 1 ≤ L + 1 := by
      have hlt_pow : x.1 + 4 < 2 ^ (x.1 + 1) := by
        have := hp.hn16
        have := Nat.lt_two_pow_self (n := x.1)
        rw [pow_succ]
        omega
      have := Nat.log_lt_of_lt_pow (by omega : x.1 + 4 ≠ 0) hlt_pow
      omega
    have hiter_T : (Nat.log 2 (x.1 + 4) + 1) * (Riter + Biter +
        ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2) ≤ 60 * P := by
      have hR : (L + 1) * Riter ≤ 24 * P :=
        mul_listMax_le (L + 1) _ _ (24 * P) fun k _ => (hstep_k k).2
      have hB : (L + 1) * Biter ≤ 16 * P :=
        mul_listMax_le (L + 1) _ _ (16 * P) fun k _ => (hstep_k k).1
      have hlog_enc : (encNat (Nat.log 2 (x.1 + 4))).length ≤ L := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self _).trans (by omega)
      have hlog2_L : (L + 1) * ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2 ≤ P :=
        hpowP_L (show 2 ≤ E by omega) (by omega)
      exact (Nat.mul_le_mul_right _ hlog_le_L).trans <| by
        rw [Nat.mul_add, Nat.mul_add]
        omega
    have hfin_in : (encFinalIn ⟨m, bKey, stT⟩).length ≤ 30 * P := by
      have hstT_enc : (encRoundState stT).length ≤ 16 * P :=
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos L)).trans (hstep_k (Nat.log 2 (x.1 + 4))).1
      have hfp_P : (encProd encUnary encUnary (m, bKey)).length ≤ P := by
        have hm_le_L : m ≤ L := by have := hp.hm_le_half; omega
        have hbKey : bKey ≤ 4000 * (L + 1) ^ 2 := bKey_le x
        simpa only [pow_one] using hpowP0 (show 1 ≤ E by omega) (by enc_len)
      enc_len [encFinalIn_apply, encFinalInFields, -encUnary_apply] at hfp_P ⊢
    exact ⟨hL_pow dFP (by dsimp only [E]; omega), hL_pow dTmax (by dsimp only [E]; omega),
      hL_pow dSt0 (by dsimp only [E]; omega), hiter_T, hfin_in,
      talFinalStage_work_bound (dFin := dFin) hq x hC hguard hp
        (by dsimp only [E]; omega) he_ge hK_ge⟩

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.Exponents
public import CslibFrontier.Computability.Complexity.FineGrained.SparsificationRounds
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.Tree
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.PolyTime
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Complexity.FineGrained.SearchStep
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.LinarithCast

/-!
# Algorithmic sparsification

The sparsification lemma of Impagliazzo, Paturi and Zane [ImpagliazzoPaturiZane2001] on the native
machines: a depth-first search of the sparsification tree, with a decider applied at its leaves,
runs within time `2 ^ (ε * n)` times the sum of a polynomial and the time of the decider on formulas
with at most `c * n + 1` clauses, on formulas with `n` variables. Hence a decider for `k`-SAT within
time `2 ^ (δ * m)` times a polynomial, on formulas with `m` clauses, gives one within time
`2 ^ ((ε + c * δ) * n)` times a polynomial, on formulas with `n` variables
(`Cslib.Complexity.exists_decidableInExpTime_numVars_of_length`), and the exponential time
hypothesis says that 3SAT is not decidable in subexponential time in the number of clauses
(`Cslib.Complexity.ETH_iff_not_decidableInSubexpTime_length`).

The search (`Cslib.Complexity.Sparsify.search`) keeps a stack of formulas and an accumulator
(`Cslib.Complexity.Sparsify.step`). It starts from the normal form of the formula
(`Cslib.Logic.PL.CNF.Sparsification.normalize`); at a sparse formula on top of the stack it runs
the decider, and at any other formula it pushes the two children of the list-level step
(`Cslib.Logic.PL.CNF.Sparsification.next`), which is polynomial-time. This is the depth-first
search of the branching tree of the list-level rule
(`Cslib.BinaryBranching.exists_iterate_searchStep`), so it visits
every leaf within twice the number of leaves of steps, which is at most `2 ^ (ε * n)` up to a
constant for the thresholds given by
`Cslib.Logic.PL.ClauseSet.Sparsification.exists_sum_choose_le`. Meanwhile the stack holds at most
`O(n)` formulas of the tree, each with `O(n + m)` clauses, and the leaves, being sparse, have at
most `c * n + 1` clauses (`Cslib.Logic.PL.ClauseSet.Sparsification.card_le_of_sparse`). The search
runs a fixed number `2 ^ (n / M + 2)` of rounds (`Cslib.Complexity.Sparsify.rounds`), the last ones
on the empty stack, for `ε = 1 / M`.

## Main definitions

* `Cslib.Complexity.Sparsify.step`, `Cslib.Complexity.Sparsify.search`: the search.

## Main results

* `Cslib.Complexity.Sparsify.search_eq_true_iff`: the search decides satisfiability.
* `Cslib.Complexity.Sparsify.decidableInExpTime_search`: the time of the search.
* `Cslib.Complexity.exists_decidableInExpTime_numVars_of_length`: from clauses to variables.
* `Cslib.Complexity.DecidableInSubexpTime.numVars_of_length`: subexponential time in the number of
  clauses gives subexponential time in the number of variables.
* `Cslib.Complexity.ETH_iff_not_decidableInSubexpTime_length`: the exponential time hypothesis in
  terms of clauses.

## References

* [R. Impagliazzo, R. Paturi, F. Zane, *Which problems have strongly exponential
  complexity?*][ImpagliazzoPaturiZane2001]
* [C. Calabro, R. Impagliazzo, R. Paturi, *A duality between clause width and clause density for
  SAT*][CalabroImpagliazzoPaturi2006]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification Turing.MultiTapeTM
open scoped List

namespace Sparsify

open ClauseSet.Sparsification (threshold base one_le_threshold BranchingRule)

/-! ### The search -/

/-- The states of the search: a stack of formulas and an accumulator. -/
abbrev State : Type := List (CNF ℕ) × Bool

/-- States encoded as framed tuples. -/
private abbrev encState : State ↪ List Bool := encProd (encList encCNF) encBool

/-- One step of the depth-first search of the sparsification tree, for width `K` and the
thresholds `threshold K α`: a sparse formula on top of the stack is popped and the decider `g` is
run on it; any other formula on top is replaced by its two children. -/
def step (K α : ℕ) (g : CNF ℕ → Bool) (s : State) : State :=
  if s.1.isEmpty then s
  else if isSparse (threshold K α) K (s.1.headD []) then (s.1.tail, s.2 || g (s.1.headD []))
  else (next (threshold K α) K (s.1.headD []) false ::
    next (threshold K α) K (s.1.headD []) true :: s.1.tail, s.2)

/-- The root of the search: the normal form of a formula of width `k`, and the formula without
clauses otherwise. -/
def root (k : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  if φ.all fun c => decide (c.length ≤ k) then normalize φ else []

/-- **The sparsification search**: run the search for `rounds M φ` rounds from the root,
and report the accumulator. -/
def search (K α k M : ℕ) (g : CNF ℕ → Bool) (φ : CNF ℕ) : Bool :=
  ((step K α g)^[rounds M φ] ([root k φ], false)).2

/-! ### The search is the depth-first search of the tree -/

variable {K α : ℕ} (hK : 1 ≤ K) (hα : 1 ≤ α)

/-- The list-level branching rule for width `K` and the thresholds `threshold K α`. -/
private abbrev rule : BranchingRule (threshold K α) ℕ {ψ : CNF ℕ // Normalized K ψ} :=
  CNF.Sparsification.rule (one_le_threshold hK hα) K

include hK hα in
private theorem step_map (g : CNF ℕ → Bool) (stk : List {ψ : CNF ℕ // Normalized K ψ})
    (acc : Bool) :
    step K α g (stk.map Subtype.val, acc) =
      Prod.map (List.map Subtype.val) id
        ((rule hK hα).tree.searchStep (fun acc t => acc || g t.val) (stk, acc)) := by
  cases stk with
  | nil => rfl
  | cons s rest =>
    have hiff := isSparse_eq_true_iff (one_le_threshold hK hα) s.property
    by_cases hs : ClauseSet.Sparsification.Sparse (threshold K α) s.val.toClauseSet
    · have hs' : isSparse (threshold K α) K s.val = true := hiff.mpr hs
      simp [step, BinaryBranching.searchStep, hs, hs', CNF.Sparsification.rule]
    · have hs' : isSparse (threshold K α) K s.val = false := by
        simpa using fun h => hs (hiff.mp h)
      simp [step, BinaryBranching.searchStep, hs, hs', rule, CNF.Sparsification.rule]

include hK hα in
private theorem iterate_step_map (g : CNF ℕ → Bool) (n : ℕ)
    (stk : List {ψ : CNF ℕ // Normalized K ψ})
    (acc : Bool) :
    (step K α g)^[n] (stk.map Subtype.val, acc) =
      Prod.map (List.map Subtype.val) id
        (((rule hK hα).tree.searchStep (fun acc t => acc || g t.val))^[n] (stk, acc)) := by
  have h : Function.Semiconj (Prod.map (List.map Subtype.val) id)
      ((rule hK hα).tree.searchStep (fun acc t => acc || g t.val)) (step K α g) :=
    fun (stk, acc) => (step_map hK hα g stk acc).symm
  exact (h.iterate_right n (stk, acc)).symm

private theorem iterate_step_nil (g : CNF ℕ → Bool) (n : ℕ) (acc : Bool) :
    (step K α g)^[n] ([], acc) = ([], acc) :=
  Function.iterate_fixed rfl n

/-! ### The root -/

private theorem normalized_root {k : ℕ} (hkK : k ≤ K) (φ : CNF ℕ) : Normalized K (root k φ) := by
  unfold root
  split_ifs with h
  · simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact normalized_normalize fun C hC => (h C hC).trans hkK
  · exact ⟨by simp, by simp, by simp, by simp [CNF.toClauseSet, ClauseSet.Sparsification.Reduced]⟩

/-- Every clause of the root has the literals of a clause of the formula. -/
private theorem exists_of_mem_root {k : ℕ} {φ : CNF ℕ} {C : Clause ℕ} (hC : C ∈ root k φ) :
    ∃ D ∈ φ, C.toFinset = D.toFinset := by
  unfold root at hC
  split_ifs at hC
  · exact exists_of_mem_normalize hC
  · simp at hC

private theorem length_root_le (k : ℕ) (φ : CNF ℕ) : (root k φ).length ≤ φ.length := by
  unfold root
  split_ifs
  · exact ((reduce_sublist _).trans (dedupClauses_sublist _)).length_le.trans
      (List.length_map _).le
  · exact Nat.zero_le _

/-- The root as a state of the list-level rule. -/
private def rootState {k : ℕ} (hkK : k ≤ K) (φ : CNF ℕ) : {ψ : CNF ℕ // Normalized K ψ} :=
  ⟨root k φ, normalized_root hkK φ⟩

private theorem mem_vars_of_mem_root {k : ℕ} {φ : CNF ℕ} :
    ∀ C ∈ (root k φ).toClauseSet, ∀ l ∈ C, l.1 ∈ φ.vars.toFinset := by
  intro C hC l hl
  obtain ⟨C', hC', rfl⟩ := mem_toClauseSet.mp hC
  obtain ⟨D, hD, hDeq⟩ := exists_of_mem_root hC'
  rw [hDeq, List.mem_toFinset] at hl
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨D, hD, hl⟩, rfl⟩)

/-! ### The states of the tree -/

/-- The bound `2 ∑_{j < K} θ j` on the occurrences of a variable in a sparse formula. -/
def occBound (K α : ℕ) : ℕ := 2 * ∑ j ∈ Finset.range K, threshold K α j

section Tree

variable {k : ℕ} (hkK : k ≤ K) {φ : CNF ℕ} {w : List Bool}
include hK hα hkK

/-- Every clause of a state of the tree has its literals in a clause of the formula. -/
private theorem exists_of_mem_walk (hw : (rule hK hα).tree.IsNodeWord (rootState hkK φ) w)
    {C : Clause ℕ} (hC : C ∈ ((rule hK hα).tree.walk (rootState hkK φ) w).val) :
    ∃ D ∈ φ, C.toFinset ⊆ D.toFinset := by
  obtain ⟨D', hD', hCD'⟩ := BranchingRule.refines_walk (one_le_threshold hK hα) hw
    C.toFinset (mem_toClauseSet.mpr ⟨C, hC, rfl⟩)
  obtain ⟨D'', hD'', rfl⟩ := mem_toClauseSet.mp hD'
  obtain ⟨D, hD, hDeq⟩ := exists_of_mem_root hD''
  exact ⟨D, hD, hDeq ▸ hCD'⟩

/-- The states of the tree have at most `m + n K X ^ (2 K)` clauses. -/
private theorem length_walk_le (hw : (rule hK hα).tree.IsNodeWord (rootState hkK φ) w) :
    ((rule hK hα).tree.walk (rootState hkK φ) w).val.length ≤
      φ.length + φ.numVars * (K * base K α ^ (2 * K)) := by
  have h : (((rule hK hα).tree.walk (rootState hkK φ) w).val.toClauseSet).card ≤
      (rootState hkK φ).val.toClauseSet.card + φ.vars.toFinset.card * (K * base K α ^ (2 * K)) :=
    BranchingRule.card_walk_le hK hα (rootState hkK φ).property.reduced
      (rootState hkK φ).property.card_le φ.vars.toFinset mem_vars_of_mem_root hw
  rw [Normalized.card_toClauseSet ((rule hK hα).tree.walk (rootState hkK φ) w).property] at h
  refine h.trans (Nat.add_le_add_right ?_ _)
  rw [Normalized.card_toClauseSet (rootState hkK φ).property]
  exact length_root_le k φ

/-- **The leaves are small.** The sparse states of the tree have at most `c * n + 1` clauses, for
`c = occBound K α`. -/
private theorem length_walk_le_of_isSparse (hw : (rule hK hα).tree.IsNodeWord (rootState hkK φ) w)
    (hs : isSparse (threshold K α) K ((rule hK hα).tree.walk (rootState hkK φ) w).val = true) :
    ((rule hK hα).tree.walk (rootState hkK φ) w).val.length ≤ occBound K α * φ.numVars + 1 := by
  set ψ := (rule hK hα).tree.walk (rootState hkK φ) w
  have hsparse := (isSparse_eq_true_iff (one_le_threshold hK hα) ψ.property).mp hs
  rw [← Normalized.card_toClauseSet ψ.property]
  refine ClauseSet.Sparsification.card_le_of_sparse (one_le_threshold hK hα) hsparse
    ψ.property.card_le φ.vars.toFinset fun C' hC' l hl => ?_
  obtain ⟨C, hC, rfl⟩ := mem_toClauseSet.mp hC'
  obtain ⟨D, hD, hCD⟩ := exists_of_mem_walk hK hα hkK hw hC
  have hl' := List.mem_toFinset.mp (hCD hl)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨D, hD, hl'⟩, rfl⟩)

/-- The states of the tree from a formula of width `k` have width `k`. -/
private theorem length_le_of_mem_walk (hφ : ∀ c ∈ φ, c.length ≤ k)
    (hw : (rule hK hα).tree.IsNodeWord (rootState hkK φ) w) {C : Clause ℕ}
    (hC : C ∈ ((rule hK hα).tree.walk (rootState hkK φ) w).val) : C.length ≤ k := by
  obtain ⟨D, hD, hCD⟩ := exists_of_mem_walk hK hα hkK hw hC
  rw [← List.toFinset_card_of_nodup
      (((rule hK hα).tree.walk (rootState hkK φ) w).property.nodup C hC)]
  exact (Finset.card_le_card hCD).trans ((List.toFinset_card_le D).trans (hφ D hD))

end Tree

/-! ### The run of the search -/

/-- The number of leaves is within the number of rounds: the bound on the binomial tail that
`Cslib.Logic.PL.ClauseSet.Sparsification.exists_sum_choose_le` provides for `ε = 1 / M`. -/
def LeafBound (K α M : ℕ) : Prop :=
  ∀ N : ℕ, ∑ j ∈ Finset.range ((K - 1) * N / α + 1),
    (N * (K * base K α ^ (2 * K))).choose j ≤ 2 ^ (N / M + 1)

open Classical in
/-- **The run of the search.** After the rounds, the stack is empty and the accumulator records
whether the decider accepts a leaf of the tree. Meanwhile the stack holds at most
`n K X ^ (2 K) + 1` states of the tree. -/
private theorem iterate_step {k M : ℕ} (hkK : k ≤ K) (hM : LeafBound K α M) (g : CNF ℕ → Bool)
    (φ : CNF ℕ) :
    (step K α g)^[rounds M φ] ([root k φ], false) =
      ([], decide (∃ w, (rule hK hα).tree.IsLeafWord (rootState hkK φ) w ∧
        g ((rule hK hα).tree.walk (rootState hkK φ) w).val = true)) ∧
    ∀ i, ∃ (stk : List {ψ : CNF ℕ // Normalized K ψ}) (acc : Bool),
      (step K α g)^[i] ([root k φ], false) = (stk.map Subtype.val, acc) ∧
      stk.length ≤ φ.numVars * (K * base K α ^ (2 * K)) + 1 ∧
      ∀ t ∈ stk, ∃ w, (rule hK hα).tree.IsNodeWord (rootState hkK φ) w ∧
        (rule hK hα).tree.walk (rootState hkK φ) w = t := by
  set R := rule hK hα
  set s₀ := rootState hkK φ
  have hred := s₀.property.reduced
  have hk0 := s₀.property.card_le
  have hlen : ∀ w, R.tree.IsLeafWord s₀ w → w.length ≤ φ.numVars * (K * base K α ^ (2 * K)) :=
    fun w hw => BranchingRule.length_le_of_isLeafWord hK hα hred hk0 φ.vars.toFinset
      mem_vars_of_mem_root hw
  obtain ⟨L, hnd, hL, N, hN, h⟩ := R.tree.exists_iterate_searchStep
    (BranchingRule.tree_terminating (one_le_threshold hK hα)) (fun acc t => acc || g t.val) s₀ hlen
  have hLcard : L.length ≤ 2 ^ (φ.numVars / M + 1) := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact (BranchingRule.card_le_of_isLeafWord hK hα hred hk0 φ.vars.toFinset mem_vars_of_mem_root
      L.toFinset fun w hw => (hL w).mp (List.mem_toFinset.mp hw)).trans (hM φ.numVars)
  have hNr : N ≤ rounds M φ := by grind [rounds, CNF.length_distinctVars, pow_succ]
  have hinit : ([root k φ], false) = ([s₀].map Subtype.val, false) := rfl
  obtain ⟨hfin, hmid⟩ := h [] false
  have hacc : (L.map (R.tree.walk s₀)).foldl (fun acc t => acc || g t.val) false =
      decide (∃ w, R.tree.IsLeafWord s₀ w ∧ g (R.tree.walk s₀ w).val = true) := by
    rw [List.foldl_or_eq, Bool.false_or, List.any_map, Bool.eq_iff_iff, List.any_eq_true,
      decide_eq_true_iff]
    simp only [hL, Function.comp_apply]
  have hN' : (step K α g)^[N] ([root k φ], false) = ([], decide (∃ w, R.tree.IsLeafWord s₀ w ∧
      g (R.tree.walk s₀ w).val = true)) := by
    rw [hinit, iterate_step_map hK hα, hfin, hacc]
    simp
  refine ⟨?_, fun i => ?_⟩
  · rw [show rounds M φ = (rounds M φ - N) + N by omega, Function.iterate_add_apply, hN',
      iterate_step_nil]
  · by_cases hi : i ≤ N
    · obtain ⟨stk, L', -, heq, hstk, hmem⟩ := hmid i hi
      refine ⟨stk, (L'.map (R.tree.walk s₀)).foldl (fun acc t => acc || g t.val) false, ?_, hstk,
        fun t ht => ?_⟩
      · rw [hinit, iterate_step_map hK hα, heq]
        simp
      · obtain ⟨w, hw, -, rfl⟩ := hmem t ht
        exact ⟨w, hw, rfl⟩
    · refine ⟨[], decide (∃ w, R.tree.IsLeafWord s₀ w ∧ g (R.tree.walk s₀ w).val = true), ?_,
        by simp, by simp⟩
      rw [show i = (i - N) + N by omega, Function.iterate_add_apply, hN', iterate_step_nil]
      rfl

include hK hα in
/-- **The search decides satisfiability.** If the decider decides satisfiability on formulas of
width `k`, the search decides satisfiability on formulas of width `k`. -/
theorem search_eq_true_iff {k M : ℕ} (hkK : k ≤ K) (hM : LeafBound K α M) {g : CNF ℕ → Bool}
    (hg : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ k) → (g ψ = true ↔ ψ.Satisfiable)) {φ : CNF ℕ}
    (hφ : ∀ c ∈ φ, c.length ≤ k) : search K α k M g φ = true ↔ φ.Satisfiable := by
  classical
  set R := rule hK hα
  set s₀ := rootState hkK φ
  have hroot : root k φ = normalize φ :=
    ite_eq_left (List.all_eq_true.mpr fun c hc => decide_eq_true (hφ c hc))
  have hsat₀ (x : ℕ → Bool) : (R.toClauseSet s₀).Sat x ↔ φ.eval x = true := by
    change (root k φ).toClauseSet.Sat x ↔ φ.eval x = true
    rw [hroot, sat_toClauseSet_normalize_iff]
  have hleaf {w : List Bool} (hw : R.tree.IsLeafWord s₀ w) :
      g (R.tree.walk s₀ w).val = true ↔ ∃ x, (R.toClauseSet (R.tree.walk s₀ w)).Sat x :=
    (hg _ fun c hc => length_le_of_mem_walk hK hα hkK hφ hw.isNodeWord hc).trans
      (exists_congr fun x => (CNF.sat_toClauseSet_iff _ x).symm)
  rw [search, (iterate_step hK hα hkK hM g φ).1, decide_eq_true_iff]
  exact ⟨fun ⟨w, hw, hgw⟩ => let ⟨x, hx⟩ := (hleaf hw).mp hgw
    ⟨x, (hsat₀ x).mp ((BranchingRule.exists_isLeafWord_sat_iff (one_le_threshold hK hα) s₀ x).mp
      ⟨w, hw, hx⟩)⟩,
    fun ⟨x, hx⟩ => let ⟨w, hw, hwx⟩ := (BranchingRule.exists_isLeafWord_sat_iff
      (one_le_threshold hK hα) s₀ x).mpr ((hsat₀ x).mpr hx)
    ⟨w, hw, (hleaf hw).mpr ⟨x, hwx⟩⟩⟩

/-! ### Polynomial-time parts -/

section PolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_isSparse_head (K α : ℕ) :
    ComputableInPolyTime (fun s : State => isSparse (threshold K α) K (s.1.headD []))
      encState encBool := by
  have h := computableInPolyTime_isSparse encNat
    (ClauseSet.Sparsification.computableInPolyTime_threshold_le K α) K
  have hH : ComputableInPolyTime (fun s : State => s.1.headD []) encState encCNF := by
    unfold encState
    fun_prop
  exact h.comp hH

private theorem computableInPolyTime_inner (K α : ℕ) :
    ComputableInPolyTime (fun s : State => (next (threshold K α) K (s.1.headD []) false ::
      next (threshold K α) K (s.1.headD []) true :: s.1.tail, s.2)) encState encState := by
  have h := computableInPolyTime_next encNat
    (ClauseSet.Sparsification.computableInPolyTime_threshold_le K α) K
  unfold encState encCNF
  fun_prop

private theorem computableInPolyTime_root (k : ℕ) :
    ComputableInPolyTime (fun φ : CNF ℕ => (([root k φ], false) : State)) encCNF
      encState := by
  have h := computableInPolyTime_normalize encNat
  unfold root encState encCNF
  fun_prop

end PolyTime

/-! ### Sizes -/

/-- A bound on the length of the encoded states of the tree. -/
private def nodeBound (K α : ℕ) (φ : CNF ℕ) : ℕ :=
  (φ.length + φ.numVars * (K * base K α ^ (2 * K))) *
    (2 * (K * (2 * (encCNF φ).length + 1)) + 1)

/-- A bound on the length of the encoded states of the search. -/
private def stateBound (K α : ℕ) (φ : CNF ℕ) : ℕ :=
  2 * ((φ.numVars * (K * base K α ^ (2 * K)) + 1) * (2 * nodeBound K α φ + 1)) + 2

private theorem length_encLiteral_le {φ : CNF ℕ} {D : Clause ℕ} (hD : D ∈ φ) {l : Literal ℕ}
    (hl : l ∈ D) : (encProd encNat encBool l).length ≤ (encCNF φ).length :=
  (length_le_encList_of_mem _ hl).trans (length_le_encList_of_mem _ hD)

section Sizes

variable {k : ℕ} (hkK : k ≤ K) {φ : CNF ℕ}
include hK hα hkK

private theorem length_encCNF_walk_le {w : List Bool}
    (hw : (rule hK hα).tree.IsNodeWord (rootState hkK φ) w) :
    (encCNF ((rule hK hα).tree.walk (rootState hkK φ) w).val).length ≤ nodeBound K α φ := by
  set ψ := (rule hK hα).tree.walk (rootState hkK φ) w
  refine (length_encList_le _ ψ.val (b := K * (2 * (encCNF φ).length + 1)) fun C hC => ?_).trans
    (Nat.mul_le_mul_right _ (length_walk_le hK hα hkK hw))
  refine (length_encList_le _ C (b := (encCNF φ).length) fun l hl => ?_).trans
    (Nat.mul_le_mul_right _ (ψ.property.length_le C hC))
  obtain ⟨D, hD, hCD⟩ := exists_of_mem_walk hK hα hkK hw hC
  exact length_encLiteral_le hD (List.mem_toFinset.mp (hCD (List.mem_toFinset.mpr hl)))

private theorem length_encState_le {stk : List {ψ : CNF ℕ // Normalized K ψ}} {acc : Bool}
    (hstk : stk.length ≤ φ.numVars * (K * base K α ^ (2 * K)) + 1)
    (hmem : ∀ t ∈ stk, ∃ w, (rule hK hα).tree.IsNodeWord (rootState hkK φ) w ∧
      (rule hK hα).tree.walk (rootState hkK φ) w = t) :
    (encState (stk.map Subtype.val, acc)).length ≤ stateBound K α φ := by
  have h := length_encList_le encCNF (stk.map Subtype.val) (b := nodeBound K α φ) fun ψ hψ => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
    obtain ⟨w, hw, rfl⟩ := hmem t ht
    exact length_encCNF_walk_le hK hα hkK hw
  rw [List.length_map] at h
  have h' := h.trans (Nat.mul_le_mul_right _ hstk)
  simp only [encState, length_encProd, encBool_apply, List.length_singleton, stateBound]
  omega

end Sizes

/-! ### The time of the search -/

include hK hα in
/-- **The time of the search.** With a decider within time `2 ^ (δ * m)` times a polynomial, on
formulas with `m` clauses, the formulas accepted by the search are decidable within time
`2 ^ ((1 / M + c * δ) * n)` times a polynomial, on formulas with `n` variables, for
`c = occBound K α`. -/
theorem decidableInExpTime_search {k M : ℕ} (hkK : k ≤ K) (hM : LeafBound K α M)
    {g : CNF ℕ → Bool} {t : CNF ℕ → ℕ} (hg : ComputableInOWithOutput g encCNF encBool t t)
    {δ : ℝ} (hδ : 0 ≤ δ) {c e : ℕ}
    (ht : ∀ ψ : CNF ℕ, (t ψ : ℝ) ≤ c * (2 ^ (δ * ψ.length) * ((encCNF ψ).length + 1) ^ e) + c) :
    DecidableInExpTime {φ | search K α k M g φ = true} encCNF CNF.numVars
      (1 / M + occBound K α * δ) := by
  obtain ⟨d, hstep⟩ := exists_computableInO_searchStep
    (by unfold encState; fun_prop : ComputableInPolyTime (fun s : State => s.1.isEmpty) encState
      encBool)
    (computableInPolyTime_isSparse_head K α)
    (by unfold encState; fun_prop : ComputableInPolyTime (fun s : State => s.1.headD []) encState
      encCNF)
    (computableInPolyTime_inner K α)
    (by unfold encState; fun_prop : ComputableInPolyTime
      (fun p : State × Bool => (p.1.1.tail, p.1.2 || p.2)) (encProd encState encBool) encState)
    hg
  have hleaf (φ : CNF ℕ) (i : ℕ) :
      let st := (step K α g)^[i] ([root k φ], false)
      (encState st).length ≤ stateBound K α φ ∧
      (st.1.isEmpty = false ∧ isSparse (threshold K α) K (st.1.headD []) = true →
        t (st.1.headD []) ≤
          expLeafTime δ c e (occBound K α * φ.numVars + 1) (nodeBound K α φ)) := by
    obtain ⟨stk, acc, heq, hstk, hmem⟩ := (iterate_step hK hα hkK hM g φ).2 i
    dsimp only
    rw [heq]
    refine ⟨length_encState_le hK hα hkK hstk hmem, fun hc => ?_⟩
    cases stk with
    | nil => simp at hc
    | cons s rest =>
      obtain ⟨w, hw, rfl⟩ := hmem s List.mem_cons_self
      simp only [List.map_cons, List.headD_cons] at hc ⊢
      exact le_expLeafTime hδ (ht _) (length_walk_le_of_isSparse hK hα hkK hw hc.2)
        (length_encCNF_walk_le hK hα hkK hw)
  obtain ⟨dn, di, T, _, hloop, hT, -⟩ := exists_computableInO_searchIterate
    (Valid := fun _ => True)
    (B := stateBound K α)
    (R := fun φ => expLeafTime δ c e (occBound K α * φ.numVars + 1) (nodeBound K α φ))
    (Q := fun φ => expLeafTime δ c e (occBound K α * φ.numVars + 1) (nodeBound K α φ))
    (computableInPolyTime_rounds M) (computableInPolyTime_root k) (step := step K α g) hstep
    (fun φ _ i _ => (hleaf φ i).1)
    (fun φ _ _ _ _ => by simp only [encBool_apply, List.length_singleton, stateBound]; omega)
    (fun φ _ i _ hc => (hleaf φ i).2 hc)
    (fun φ _ i _ hc => (hleaf φ i).2 hc)
  have hnum (φ : CNF ℕ) : φ.numVars ≤ (encCNF φ).length :=
    φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  have hnode : PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) (nodeBound K α) := by
    have hm (φ : CNF ℕ) : φ.length ≤ (encCNF φ).length := length_le_length_encList _ φ
    unfold nodeBound
    growth_poly [hnum, hm]
  obtain ⟨C₀, E, hbound⟩ := search_exp_time_bound hδ
    (A := fun φ => ((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di)
    (B := fun φ => 2 * (2 * stateBound K α φ + 1) ^ d + stateBound K α φ +
      ((encNat (rounds M φ)).length + 1) ^ 2)
    (by growth_poly)
    (by
      unfold stateBound
      growth_poly [hnum, hnode, length_encNat_rounds])
    hnode (rounds_add_one_le M)
  exact DecidableInExpTime.of_computableInO hloop.snd' (fun _ => Iff.rfl) C₀ E fun φ =>
    (Nat.cast_le.mpr (hT φ trivial)).trans (hbound φ)

end Sparsify

/-! ### From clauses to variables -/

/-- **Sparsification on the native machines** [ImpagliazzoPaturiZane2001]. For every width `k` and
every `ε > 0` there is a constant `c` such that, for every `δ ≥ 0`, a decider for `k`-SAT within
time `2 ^ (δ * m)` times a polynomial in the length of the encoded formula, on formulas with `m`
clauses, gives a decider for `k`-SAT within time `2 ^ ((ε + c * δ) * n)` times a polynomial, on
formulas with `n` variables. -/
theorem exists_decidableInExpTime_numVars_of_length (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ δ : ℝ, 0 ≤ δ → DecidableInExpTime (KSAT k) encCNF List.length δ →
      DecidableInExpTime (KSAT k) encCNF CNF.numVars (ε + c * δ) := by
  set K := max k 1
  have hK : 1 ≤ K := le_max_right _ _
  have hkK : k ≤ K := le_max_left _ _
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMε : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMpos, mul_comm, ← div_lt_iff₀ hε]
    exact hM
  obtain ⟨α, hα, hcount⟩ :=
    ClauseSet.Sparsification.exists_sum_choose_le hK (ε := 1 / M) (by positivity)
  have hLB : Sparsify.LeafBound K α M := fun N => by
    have hlt : N < M * (N / M + 1) := by
      have := Nat.mod_lt N (Nat.cast_pos.mp hMpos)
      have := Nat.div_add_mod N M
      nlinarith
    have h₂ : (1 / M : ℝ) * N ≤ ((N / M + 1 : ℕ) : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hMpos]
      cast_linarith [hlt]
    exact_mod_cast (hcount N).trans
      (Real.rpow_natCast 2 _ ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) h₂)
  refine ⟨Sparsify.occBound K α, fun δ hδ h => ?_⟩
  obtain ⟨e, h⟩ := h
  obtain ⟨g, t, c, hg, hgA, ht⟩ := h.exists_computableInO
  have hgsat (ψ : CNF ℕ) (hψ : ∀ c ∈ ψ, c.length ≤ k) : g ψ = true ↔ ψ.Satisfiable := by
    rw [← hgA]
    exact ⟨And.right, And.intro hψ⟩
  have hsearch := Sparsify.decidableInExpTime_search hK hα hkK hLB hg hδ ht
  have heq : KSAT k = {φ : CNF ℕ | (φ.all fun c => decide (c.length ≤ k)) = true} ∩
      {φ | Sparsify.search K α k M g φ = true} := by
    ext φ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.all_eq_true, decide_eq_true_eq]
    exact and_congr_right fun hw => (Sparsify.search_eq_true_iff hK hα hkK hLB hgsat hw).symm
  rw [heq]
  exact (hsearch.inter (computableInPolyTime_all_length_le k) (by positivity)).mono
    (by linarith)

/-- **Subexponential time in the clauses gives subexponential time in the variables**
[ImpagliazzoPaturiZane2001]: if `k`-SAT is decidable within time `2 ^ (δ * m)` times a polynomial
for every `δ > 0`, on formulas with `m` clauses, it is decidable within time `2 ^ (δ * n)` times a
polynomial for every `δ > 0`, on formulas with `n` variables. -/
theorem DecidableInSubexpTime.numVars_of_length {k : ℕ}
    (h : DecidableInSubexpTime (KSAT k) encCNF List.length) :
    DecidableInSubexpTime (KSAT k) encCNF CNF.numVars := by
  intro δ hδ
  obtain ⟨c, hc⟩ := exists_decidableInExpTime_numVars_of_length k (half_pos hδ)
  have hδ' : 0 < δ / 2 / (c + 1) := by positivity
  refine (hc _ hδ'.le (h _ hδ')).mono ?_
  have h := natCast_mul_div_add_one_le (half_pos hδ).le c
  linarith

/-- **The exponential time hypothesis in terms of clauses** [ImpagliazzoPaturiZane2001]: `ETH`
holds exactly when 3SAT is not decidable in subexponential time in the number of clauses. -/
theorem ETH_iff_not_decidableInSubexpTime_length :
    ETH ↔ ¬DecidableInSubexpTime ThreeSAT encCNF List.length :=
  ⟨fun hETH hClauses => hETH (DecidableInSubexpTime.numVars_of_length (k := 3) hClauses),
    ETH_of_not_decidableInSubexpTime_length⟩

end Cslib.Complexity

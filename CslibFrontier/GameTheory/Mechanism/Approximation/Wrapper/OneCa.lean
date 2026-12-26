/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.Internal
import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper.LocalApprox
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# Multi-Minded Single-Value Subprocedure (`1-CA-PROC`)

Formalizes `1-CA-PROC` from [Lavi2007] §12.5 (Definition 12.46, Lemma 12.47, and the
very-weak-dominance step toward Theorem 12.51, pp. 325–327), together with the unit-value
impossibility theorem (`oneCaProc_not_isUndominatedImpl_unit`) separating `IsUndominatedImpl` from
`IsVeryWeaklyDominatedClassImpl` under initial bids `vᵢ⁰ = 1`.

## References

* [R. Lavi, *Computationally Efficient Approximation Mechanisms*, Chapter 12, §12.5,
  pp. 321–327][Lavi2007]
-/

public section

namespace Cslib.GameTheory.Mechanism.Wrapper

open Finset Internal

/-! ### Core `1-CA-PROC` Definitions and Strategy Class -/

section OneCaDefs

variable {N M : Type*} [Fintype M] [DecidableEq M]

/-- Items not allocated to any player in `X` under bundle assignment `s` ([Lavi2007], p. 325). -/
@[expose] def freeItems (X : Finset N) (s : N → Finset M) : Finset M :=
  Finset.univ \ X.biUnion s

/-- Intermediate state visible to player `i` at a `1-CA-PROC` shrink query ([Lavi2007],
Definition 12.46, p. 325). -/
structure OneCaShrinkView (N M : Type*) where
  /-- Past wrapper states (strictly earlier iterations). -/
  past : List (WrapperState N M)
  /-- Wrapper state at the start of the current iteration `j`. -/
  state : WrapperState N M
  /-- Current tentative winner allocation `W_j`. -/
  currentWinners : Finset N
  /-- Current max-bidder allocation `M_j`. -/
  currentMax : Finset N
  /-- Current greedy allocation `GREEDY_j`. -/
  currentGreedy : Finset N
  /-- Current bundles `s^{j+1}` (updated for players already processed in this iteration). -/
  currentBundles : N → Finset M

/-- Full-history adaptive strategy for `Wrapper + 1-CA-PROC`. -/
structure OneCaStrategy (N M : Type*) where
  /-- Bundle shrink choice during `1-CA-PROC` (`some b` to shrink, `none` to stay silent). -/
  shrink : OneCaShrinkView N M → Option (Finset M)
  /-- Step-2 choice when an active nonwinner (`true` doubles, `false` permanently retires). -/
  double : List (WrapperState N M) → WrapperState N M → Finset N → (N → Finset M) → Bool

/-- Validity of a shrink choice `b`: nonempty, in `Free(G, s) ∩ cur`, of size at most `⌊√m⌋`. -/
@[expose] def IsValidShrink (G : Finset N) (s : N → Finset M) (cur b : Finset M) : Prop :=
  b.Nonempty ∧ b ⊆ freeItems G s ∩ cur ∧ b.card ≤ Nat.sqrt (Fintype.card M)

instance (G : Finset N) (s : N → Finset M) (cur b : Finset M) :
    Decidable (IsValidShrink G s cur b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Accumulator state inside one iteration of `1-CA-PROC` ([Lavi2007], Def. 12.46). -/
structure OneCaAcc (N M : Type*) where
  /-- Current tentative winner set `W_j`. -/
  wSet : Finset N
  /-- Current max-bidder candidate set `M_j`. -/
  mSet : Finset N
  /-- Current greedy candidate set `GREEDY_j`. -/
  gSet : Finset N
  /-- Current player bundle assignment `s^{j+1}`. -/
  bundles : N → Finset M

/-- Effective bundle selected for player `i` during one step of `1-CA-PROC`. -/
@[expose] def oneCaPickBundle [LinearOrder N] (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) (acc : OneCaAcc N M) (i : N) :
    Finset M :=
  if i ∈ st.winners then acc.bundles i
  else
    let view : OneCaShrinkView N M := ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩
    match (σ i).shrink view with
    | some b => if IsValidShrink acc.gSet acc.bundles (acc.bundles i) b then b else acc.bundles i
    | none => acc.bundles i

/-- One player step of the descending-value loop in `1-CA-PROC` ([Lavi2007], Def. 12.46). -/
@[expose] def oneCaStep [LinearOrder N] (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) (acc : OneCaAcc N M) (i : N) :
    OneCaAcc N M :=
  let bNew := oneCaPickBundle σ past st acc i
  let sNext := Function.update acc.bundles i bNew
  if bNew.card ≤ Nat.sqrt (Fintype.card M) then
    let wNext := if bNew ⊆ freeItems acc.wSet sNext then insert i acc.wSet else acc.wSet
    let mNext := if bNew ⊆ freeItems acc.mSet sNext then insert i acc.mSet else acc.mSet
    let gNext := if bNew ⊆ freeItems acc.gSet sNext then insert i acc.gSet else acc.gSet
    ⟨wNext, mNext, gNext, sNext⟩
  else
    ⟨acc.wSet, acc.mSet, acc.gSet, sNext⟩

private def oneCaRel [LinearOrder N] (v : N → ℕ) (i k : N) : Prop :=
  v k < v i ∨ (v k = v i ∧ i ≤ k)

private instance [LinearOrder N] (v : N → ℕ) : DecidableRel (oneCaRel v) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _ ∧ _))

private instance [LinearOrder N] (v : N → ℕ) : Std.Total (oneCaRel v) :=
  ⟨fun _ _ => by grind [oneCaRel]⟩

private instance [LinearOrder N] (v : N → ℕ) : IsTrans N (oneCaRel v) :=
  ⟨fun _ _ _ _ _ => by grind [oneCaRel]⟩

private instance [LinearOrder N] (v : N → ℕ) : Std.Antisymm (oneCaRel v) :=
  ⟨fun _ _ _ _ => by grind [oneCaRel]⟩

private def oneCaSelectBest (v : N → ℕ) (acc : OneCaAcc N M) : Finset N :=
  let sumW := ∑ k ∈ acc.wSet, v k
  let sumM := ∑ k ∈ acc.mSet, v k
  let sumG := ∑ k ∈ acc.gSet, v k
  if sumM ≤ sumW ∧ sumG ≤ sumW then acc.wSet else if sumG ≤ sumM then acc.mSet else acc.gSet

private def oneCaRunAcc [Fintype N] [LinearOrder N] (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) : OneCaAcc N M :=
  let order := (Finset.univ.filter fun i => 0 < st.val i).sort (oneCaRel st.val)
  match order with
  | [] => ⟨st.winners, ∅, ∅, st.bundle⟩
  | iMax :: _ => order.foldl (oneCaStep σ past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩

/-- **The `1-CA-PROC` subprocedure** ([Lavi2007], Def. 12.46, p. 325) for single-value
combinatorial auctions. Initializes `s_i^0 = Finset.univ`. -/
@[nospecialize, noinline]
def oneCaProc [Fintype N] [LinearOrder N] : WrapperProc N M (OneCaStrategy N M) where
  initBundle := fun _ => Finset.univ
  proc σ past st :=
    let acc := oneCaRunAcc σ past st
    (oneCaSelectBest st.val acc, acc.bundles)
  chooseDouble s past st W' s' := s.double past st W' s'

/-- `oneCaProc` initializes every player's bundle to `Finset.univ`. -/
theorem oneCaProc_initBundle [Fintype N] [LinearOrder N] :
    (oneCaProc (N := N) (M := M)).initBundle = fun _ => Finset.univ := by rfl

/-- `oneCaProc` delegates step-2 doubling decisions to `OneCaStrategy.double`. -/
theorem oneCaProc_chooseDouble [Fintype N] [LinearOrder N] (s : OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) (W' : Finset N) (s' : N → Finset M) :
    (oneCaProc (N := N) (M := M)).chooseDouble s past st W' s' = s.double past st W' s' := by rfl

/-- Stepping equation for `oneCaProc.proc` given an explicit descending active-player order
`iMax :: tl` (with deterministic tie-breaking by `≤` on `N`). -/
theorem oneCaProc_proc_of_order [Fintype N] [LinearOrder N] (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) {iMax : N} {tl : List N}
    (hnodup : (iMax :: tl).Nodup)
    (hmem : ∀ x, x ∈ Finset.univ.filter (fun i => 0 < st.val i) ↔ x ∈ iMax :: tl)
    (hpair : (iMax :: tl).Pairwise fun i k =>
      st.val k < st.val i ∨ (st.val k = st.val i ∧ i ≤ k)) :
    let acc := (iMax :: tl).foldl (oneCaStep σ past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩
    let sumW := ∑ k ∈ acc.wSet, st.val k
    let sumM := ∑ k ∈ acc.mSet, st.val k
    let sumG := ∑ k ∈ acc.gSet, st.val k
    (oneCaProc (N := N) (M := M)).proc σ past st =
      (if sumM ≤ sumW ∧ sumG ≤ sumW then acc.wSet
       else if sumG ≤ sumM then acc.mSet else acc.gSet,
       acc.bundles) := by
  have hord : (Finset.univ.filter fun i => 0 < st.val i).sort (oneCaRel st.val) = iMax :: tl :=
    ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).2 fun x => by
      rw [Finset.mem_sort, hmem]).eq_of_pairwise
      (fun _ _ _ _ h1 h2 => Std.Antisymm.antisymm (r := oneCaRel st.val) _ _ h1 h2)
      (Finset.pairwise_sort _ _) hpair
  dsimp only [oneCaProc, oneCaRunAcc, oneCaSelectBest]
  rw [hord]

/-- **Loser-if-silent** condition for player `i` at a `1-CA-PROC` shrink query ([Lavi2007],
§12.5, p. 325). -/
@[expose] def IsLoserIfSilent (p : SingleValuePlayer M) (i : N)
    (view : OneCaShrinkView N M) : Prop :=
  p.value / 2 ≤ (view.state.val i : ℝ) ∧
  i ∉ view.currentWinners ∧ i ∉ view.currentMax ∧ i ∉ view.currentGreedy ∧
  ¬ ((view.state.bundle i).card ≤ Nat.sqrt (Fintype.card M) ∧
      (view.state.bundle i ⊆ freeItems view.currentWinners view.currentBundles ∨
       view.state.bundle i ⊆ freeItems view.currentMax view.currentBundles ∨
       view.state.bundle i ⊆ freeItems view.currentGreedy view.currentBundles))

/-- **Canonical strategy class `D_i`** for player `i` with valuation `p` in `Wrapper + 1-CA-PROC`
(after [Lavi2007], §12.5, p. 325; `#7789`). -/
@[expose] def oneCaStrategyClass (p : SingleValuePlayer M) (i : N) : Set (OneCaStrategy N M) :=
  {s |
    (∀ view b, s.shrink view = some b →
      IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b →
      b ∈ p.desired) ∧
    (∀ view, IsLoserIfSilent p i view →
      (∃ b, IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b ∧
        b ∈ p.desired) →
      ∃ b, s.shrink view = some b ∧
        IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b ∧
        b ∈ p.desired) ∧
    (∀ past st W' s',
      (p.value < 2 * (st.val i : ℝ) → s.double past st W' s' = false) ∧
      (2 * (st.val i : ℝ) < p.value → s.double past st W' s' = true))}

/-- Noncomputable very-weak-dominance map into `oneCaStrategyClass p i` (`Classical.choose`,
`#7789`). -/
@[expose] noncomputable def dominateOneCaStrategy (p : SingleValuePlayer M) (i : N)
    (st : OneCaStrategy N M) : OneCaStrategy N M where
  shrink view := by
    classical
    let fallback : Option (Finset M) :=
      if IsLoserIfSilent p i view then
        if h : ∃ b, IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b ∧
            b ∈ p.desired then some h.choose else none
      else none
    exact match st.shrink view with
    | some b =>
      if IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b ∧
          b ∈ p.desired then some b
      else fallback
    | none => fallback
  double past st' W' s' := by
    classical
    exact if p.value < 2 * (st'.val i : ℝ) then false
    else if 2 * (st'.val i : ℝ) < p.value then true
    else st.double past st' W' s'

/-- `dominateOneCaStrategy p i st` always lies in `oneCaStrategyClass p i`. -/
theorem dominateOneCaStrategy_mem (p : SingleValuePlayer M) (i : N) (st : OneCaStrategy N M) :
    dominateOneCaStrategy p i st ∈ oneCaStrategyClass p i := by
  classical
  refine ⟨fun view b hsb _ => ?_, fun view hlis hex => ?_,
    fun _ _ _ _ => ⟨fun hgt => ite_eq_left hgt, fun hlt => by
      simp only [dominateOneCaStrategy, not_lt.2 hlt.le, hlt, ↓reduceIte]⟩⟩
  · dsimp only [dominateOneCaStrategy] at hsb
    cases hst : st.shrink view <;> simp only [hst] at hsb
    · split_ifs at hsb with _ h2
      exact Option.some.inj hsb ▸ h2.choose_spec.2
    · split_ifs at hsb with h0 _ h2
      exacts [Option.some.inj hsb ▸ h0.2, Option.some.inj hsb ▸ h2.choose_spec.2]
  · dsimp only [dominateOneCaStrategy]
    cases st.shrink view with
    | none => exact ⟨hex.choose, by simp only [hlis, hex, ↓reduceDIte, ↓reduceIte], hex.choose_spec⟩
    | some b₀ =>
      by_cases h0 : IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b₀ ∧
          b₀ ∈ p.desired
      exacts [⟨b₀, ite_eq_left h0, h0⟩,
        ⟨hex.choose, by simp only [h0, ↓reduceIte, hlis, hex, ↓reduceDIte], hex.choose_spec⟩]

end OneCaDefs

/-! ### Private `1-CA-PROC` Loop Invariants and Turn Decomposition -/

section OneCaStepHelpers

variable {N M : Type*} [Fintype M] [DecidableEq M]

private theorem subset_freeItems_iff (X : Finset N) (s : N → Finset M) (b : Finset M) :
    b ⊆ freeItems X s ↔ ∀ k ∈ X, Disjoint b (s k) := by
  rw [freeItems, Finset.subset_sdiff, and_iff_right (Finset.subset_univ b),
    Finset.disjoint_biUnion_right]

private theorem freeItems_update_of_notMem [DecidableEq N] {X : Finset N} {i : N} (hi : i ∉ X)
    (s : N → Finset M) (b : Finset M) : freeItems X (Function.update s i b) = freeItems X s := by
  rw [freeItems, freeItems, Finset.biUnion_congr rfl fun k hk =>
    Function.update_of_ne (ne_of_mem_of_not_mem hk hi) b s]

private inductive OneCaCand | w | m | g

private def OneCaCand.get (acc : OneCaAcc N M) : OneCaCand → Finset N
  | .w => acc.wSet | .m => acc.mSet | .g => acc.gSet

private def OneCaCand.init (st : WrapperState N M) (iMax : N) : OneCaCand → Finset N
  | .w => st.winners | .m => {iMax} | .g => ∅

private def oneCaAdmit [DecidableEq N] (i : N) (b : Finset M) (s : N → Finset M) (A : Finset N) :
    Finset N :=
  if b.card ≤ Nat.sqrt (Fintype.card M) ∧ b ⊆ freeItems A s then insert i A else A

private theorem oneCaAdmit_bounds [DecidableEq N] (i : N) (b : Finset M) (s : N → Finset M)
    (A : Finset N) : A ⊆ oneCaAdmit i b s A ∧ oneCaAdmit i b s A ⊆ insert i A := by
  unfold oneCaAdmit
  split_ifs
  exacts [⟨Finset.subset_insert _ _, Subset.rfl⟩, ⟨Subset.rfl, Finset.subset_insert _ _⟩]

private theorem self_mem_oneCaAdmit [DecidableEq N] (i : N) (b : Finset M) (s : N → Finset M)
    (A : Finset N) :
    i ∈ oneCaAdmit i b s A ↔
      i ∈ A ∨ (b.card ≤ Nat.sqrt (Fintype.card M) ∧ b ⊆ freeItems A s) := by
  unfold oneCaAdmit
  split_ifs with h <;> simp only [Finset.mem_insert_self, h, and_self, or_true, or_false]

private theorem isLoserIfSilent_iff_cand (p : SingleValuePlayer M) (i : N)
    (past : List (WrapperState N M)) (st : WrapperState N M) (acc : OneCaAcc N M) :
    IsLoserIfSilent p i ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ ↔
      p.value / 2 ≤ (st.val i : ℝ) ∧ (∀ c : OneCaCand, i ∉ c.get acc) ∧
      ∀ c : OneCaCand, ¬ ((st.bundle i).card ≤ Nat.sqrt (Fintype.card M) ∧
        st.bundle i ⊆ freeItems (c.get acc) acc.bundles) :=
  and_congr_right fun _ => ⟨fun ⟨hW, hM, hG, hnf⟩ =>
      ⟨fun c => by cases c <;> assumption, fun c ⟨hc, hf⟩ => hnf ⟨hc, by cases c <;> tauto⟩⟩,
    fun ⟨hnot, hnf⟩ => ⟨hnot .w, hnot .m, hnot .g, fun ⟨hc, h⟩ => by
      rcases h with h | h | h
      exacts [hnf .w ⟨hc, h⟩, hnf .m ⟨hc, h⟩, hnf .g ⟨hc, h⟩]⟩⟩

omit [Fintype M] [DecidableEq M] in
private theorem oneCaSelectBest_props (v : N → ℕ) (acc : OneCaAcc N M) :
    (∃ c : OneCaCand, oneCaSelectBest v acc = c.get acc) ∧
    ∀ c : OneCaCand, ∑ k ∈ c.get acc, v k ≤ ∑ k ∈ oneCaSelectBest v acc, v k := by
  simp only [oneCaSelectBest]
  split_ifs
  · exact ⟨⟨.w, rfl⟩, fun c => by cases c <;> simp only [OneCaCand.get] <;> omega⟩
  · exact ⟨⟨.m, rfl⟩, fun c => by cases c <;> simp only [OneCaCand.get] <;> omega⟩
  · exact ⟨⟨.g, rfl⟩, fun c => by cases c <;> simp only [OneCaCand.get] <;> omega⟩

variable [LinearOrder N]

private structure OneCaSetInv (init active : Finset N) (visited : List N)
    (s : N → Finset M) (A : Finset N) : Prop where
  sub_active : A ⊆ active
  init_sub : init ⊆ A
  sub_init_or_visited : ∀ k ∈ A, k ∈ init ∨ k ∈ visited
  pw : (A : Set N).PairwiseDisjoint s
  pareto : ∀ k ∈ visited, k ∉ A → (s k).card ≤ Nat.sqrt (Fintype.card M) →
    ∃ l ∈ A, ¬ Disjoint (s k) (s l)

private structure OneCaFoldInv (st : WrapperState N M) (active : Finset N) (iMax : N)
    (visited : List N) (acc : OneCaAcc N M) : Prop where
  cand : ∀ c : OneCaCand, OneCaSetInv (c.init st iMax) active visited acc.bundles (c.get acc)
  bundle_sub : ∀ k, acc.bundles k ⊆ st.bundle k
  bundle_unvisited : ∀ k, k ∉ visited → acc.bundles k = st.bundle k
  bundle_nonempty : ∀ k, (acc.bundles k).Nonempty
  bundle_dichotomy : ∀ k,
    acc.bundles k = Finset.univ ∨ (acc.bundles k).card ≤ Nat.sqrt (Fintype.card M)
  g_small : ∀ k ∈ acc.gSet, (acc.bundles k).card ≤ Nat.sqrt (Fintype.card M)
  g_first_shrink : ∀ k ∈ visited, (st.bundle k).card = Fintype.card M →
    (acc.bundles k).card < Fintype.card M → k ∈ acc.gSet

private structure OneCaStateInv (st : WrapperState N M) : Prop where
  disj : Disjoint st.winners st.losers
  pw : (st.winners : Set N).PairwiseDisjoint st.bundle
  nonempty : ∀ i, (st.bundle i).Nonempty
  dichotomy : ∀ i, st.bundle i = Finset.univ ∨ (st.bundle i).card ≤ Nat.sqrt (Fintype.card M)

section StepLemmas

variable {σ : N → OneCaStrategy N M} {past : List (WrapperState N M)} {st : WrapperState N M}
  {acc : OneCaAcc N M} {i : N}

private theorem oneCaStep_bundles :
    (oneCaStep σ past st acc i).bundles =
      Function.update acc.bundles i (oneCaPickBundle σ past st acc i) := by
  dsimp only [oneCaStep]
  split_ifs <;> rfl

private theorem oneCaStep_cand (c : OneCaCand) :
    c.get (oneCaStep σ past st acc i) =
      oneCaAdmit i (oneCaPickBundle σ past st acc i)
        (Function.update acc.bundles i (oneCaPickBundle σ past st acc i)) (c.get acc) := by
  dsimp only [oneCaStep, oneCaAdmit]
  by_cases h : (oneCaPickBundle σ past st acc i).card ≤ Nat.sqrt (Fintype.card M) <;>
    cases c <;> simp only [OneCaCand.get, h, true_and, false_and, ↓reduceIte]

private theorem oneCaStep_cand_sub (c : OneCaCand) :
    c.get acc ⊆ c.get (oneCaStep σ past st acc i) :=
  oneCaStep_cand (σ := σ) (past := past) (st := st) (acc := acc) (i := i) c ▸
    (oneCaAdmit_bounds ..).1

private theorem self_mem_oneCaStep (c : OneCaCand) (hi : i ∉ c.get acc) :
    i ∈ c.get (oneCaStep σ past st acc i) ↔
      (oneCaPickBundle σ past st acc i).card ≤ Nat.sqrt (Fintype.card M) ∧
        oneCaPickBundle σ past st acc i ⊆ freeItems (c.get acc) acc.bundles := by
  rw [oneCaStep_cand, self_mem_oneCaAdmit, freeItems_update_of_notMem hi, or_iff_right hi]

private theorem oneCaPickBundle_of_valid {b : Finset M} (hW : i ∉ st.winners)
    (hsh : (σ i).shrink ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ = some b)
    (hval : IsValidShrink acc.gSet acc.bundles (acc.bundles i) b) :
    oneCaPickBundle σ past st acc i = b := by
  simp only [oneCaPickBundle, hW, ↓reduceIte, hsh, hval]

private theorem oneCaPickBundle_cases :
    oneCaPickBundle σ past st acc i = acc.bundles i ∨
      (i ∉ st.winners ∧
       (σ i).shrink ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ =
         some (oneCaPickBundle σ past st acc i) ∧
       IsValidShrink acc.gSet acc.bundles (acc.bundles i) (oneCaPickBundle σ past st acc i)) := by
  unfold oneCaPickBundle
  split_ifs with hW
  · exact Or.inl rfl
  · dsimp only
    cases (σ i).shrink ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ with
    | none => exact Or.inl rfl
    | some b =>
      dsimp only
      split_ifs with hval
      exacts [Or.inr ⟨hW, rfl, hval⟩, Or.inl rfl]

private theorem oneCaPickBundle_of_not_valid
    (h : i ∉ st.winners → ∀ b,
      (σ i).shrink ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ = some b →
      ¬ IsValidShrink acc.gSet acc.bundles (acc.bundles i) b) :
    oneCaPickBundle σ past st acc i = acc.bundles i :=
  (oneCaPickBundle_cases (σ := σ) (past := past) (st := st) (acc := acc) (i := i)).resolve_right
    fun ⟨hW, hsh, hval⟩ => h hW _ hsh hval

private theorem oneCaPickBundle_subset : oneCaPickBundle σ past st acc i ⊆ acc.bundles i :=
  (oneCaPickBundle_cases (σ := σ) (past := past) (st := st) (acc := acc) (i := i)).elim (·.le)
    fun ⟨_, _, _, hsub, _⟩ => hsub.trans Finset.inter_subset_right

private theorem oneCaFold_frame (rem : List N) (acc : OneCaAcc N M) :
    let accEnd := rem.foldl (oneCaStep σ past st) acc
    (∀ c : OneCaCand, c.get acc ⊆ c.get accEnd) ∧
    (∀ k, k ∉ rem → accEnd.bundles k = acc.bundles k) ∧
    (∀ c : OneCaCand, ∀ k, k ∉ rem → k ∉ c.get acc → k ∉ c.get accEnd) := by
  induction rem generalizing acc with
  | nil => exact ⟨fun _ => Subset.rfl, fun _ _ => rfl, fun _ _ _ h => h⟩
  | cons a tl ih =>
    obtain ⟨hsub, hbun, hnot⟩ := ih (oneCaStep σ past st acc a)
    exact ⟨fun c => (oneCaStep_cand_sub c).trans (hsub c),
      fun k hk =>
        let ⟨hka, hktl⟩ := not_or.1 (List.mem_cons.not.1 hk)
        (hbun k hktl).trans ((congrFun oneCaStep_bundles k).trans (Function.update_of_ne hka ..)),
      fun c k hk hkC =>
        let ⟨hka, hktl⟩ := not_or.1 (List.mem_cons.not.1 hk)
        hnot c k hktl fun h => (Finset.mem_insert.1 ((oneCaAdmit_bounds a _ _ _).2
          (oneCaStep_cand (σ := σ) (past := past) (st := st) (acc := acc) (i := a) c ▸ h))).elim
          hka hkC⟩

omit [Fintype M] [DecidableEq M] in
private theorem update_apply_prop {f : N → Finset M} {v : Finset M} {P : N → Finset M → Prop}
    (hi : P i v) (hf : ∀ k, P k (f k)) (k : N) : P k (Function.update f i v k) := by
  rcases eq_or_ne k i with rfl | h
  exacts [(Function.update_self k v f).symm ▸ hi, (Function.update_of_ne h v f).symm ▸ hf k]

private theorem oneCaSetInv_step {init active A : Finset N} {visited : List N}
    {s : N → Finset M} {bNew : Finset M}
    (hA : OneCaSetInv init active visited s A) (hi_act : i ∈ active) (hi_fresh : i ∉ visited)
    (hb_sub : bNew ⊆ s i) (hpres : ∀ k ∈ visited, ∀ l ∈ A, Function.update s i bNew l = s l) :
    OneCaSetInv init active (i :: visited) (Function.update s i bNew)
      (oneCaAdmit i bNew (Function.update s i bNew) A) := by
  obtain ⟨hsub, hupper⟩ := oneCaAdmit_bounds i bNew (Function.update s i bNew) A
  refine ⟨hupper.trans (Finset.insert_subset_iff.2 ⟨hi_act, hA.sub_active⟩),
    hA.init_sub.trans hsub,
    fun k hk => (Finset.mem_insert.1 (hupper hk)).elim (fun h => Or.inr (h ▸ List.mem_cons_self))
      fun hk' => (hA.sub_init_or_visited k hk').imp_right (List.mem_cons_of_mem i),
    ?_, fun k hk hkNotA' hkCard => (List.mem_cons.1 hk).elim (fun h => by
      subst h
      rw [Function.update_self] at hkCard ⊢
      have hnf : ¬ bNew ⊆ freeItems A (Function.update s k bNew) := fun hf =>
        hkNotA' ((self_mem_oneCaAdmit ..).2 (Or.inr ⟨hkCard, hf⟩))
      obtain ⟨l, hl, hnd⟩ := by simpa only [subset_freeItems_iff, not_forall] using hnf
      exact ⟨l, hsub hl, hnd⟩) fun hkvis => by
      rw [Function.update_of_ne fun h : k = i => hi_fresh (h ▸ hkvis)] at hkCard ⊢
      obtain ⟨l, hl, hnd⟩ := hA.pareto k hkvis (fun h => hkNotA' (hsub h)) hkCard
      exact ⟨l, hsub hl, (hpres k hkvis l hl).symm ▸ hnd⟩⟩
  have hsub_u := update_apply_prop (f := s) (i := i) (P := fun k b => b ⊆ s k) hb_sub
    fun _ => Subset.rfl
  have hpw0 : (A : Set N).PairwiseDisjoint (Function.update s i bNew) := fun a ha b hb hne =>
    (hA.pw ha hb hne).mono (hsub_u a) (hsub_u b)
  unfold oneCaAdmit
  split_ifs with h
  exacts [Finset.coe_insert i A ▸ hpw0.insert fun k hk _ =>
      (Function.update_self i bNew s).symm ▸ (subset_freeItems_iff _ _ _).1 h.2 k hk, hpw0]

private theorem oneCaStep_preserves_inv {active : Finset N} {iMax : N} {visited : List N}
    (hinv : OneCaFoldInv st active iMax visited acc)
    (hi_act : i ∈ active) (hi_fresh : i ∉ visited) (hiMax_vis : visited ≠ [] → iMax ∈ visited) :
    OneCaFoldInv st active iMax (i :: visited) (oneCaStep σ past st acc i) := by
  set bNew := oneCaPickBundle σ past st acc i with hbNew
  have hb_cases := oneCaPickBundle_cases (σ := σ) (past := past) (st := st) (acc := acc) (i := i)
  have hg_vis {k : N} (hk : k ∈ acc.gSet) : k ∈ visited :=
    ((hinv.cand .g).sub_init_or_visited k hk).resolve_left (Finset.notMem_empty _)
  have hsNext_pres (c : OneCaCand) (k : N) (hk : k ∈ visited) (l : N) (hl : l ∈ c.get acc) :
      Function.update acc.bundles i bNew l = acc.bundles l := by
    by_cases hli : l = i
    · subst hli
      have hinit := ((hinv.cand c).sub_init_or_visited l hl).resolve_right hi_fresh
      cases c
      exacts [(Function.update_self l bNew acc.bundles).trans
          (oneCaPickBundle_of_not_valid fun h => absurd hinit h),
        absurd (Finset.mem_singleton.1 hinit ▸ hiMax_vis (List.ne_nil_of_mem hk)) hi_fresh,
        (Finset.notMem_empty _ hinit).elim]
    · exact Function.update_of_ne hli ..
  have hstep_bun {P : N → Finset M → Prop} (hi : P i bNew) (hf : ∀ k, P k (acc.bundles k)) (k : N) :
      P k ((oneCaStep σ past st acc i).bundles k) :=
    oneCaStep_bundles (σ := σ) (past := past) (st := st) (acc := acc) (i := i) ▸
      update_apply_prop hi hf k
  refine ⟨fun c => by
      rw [oneCaStep_bundles, oneCaStep_cand]
      exact oneCaSetInv_step (hinv.cand c) hi_act hi_fresh oneCaPickBundle_subset (hsNext_pres c),
    hstep_bun (P := fun k b => b ⊆ st.bundle k) (oneCaPickBundle_subset.trans (hinv.bundle_sub i))
      hinv.bundle_sub,
    fun k hk =>
      let ⟨hki, hkvis⟩ := not_or.1 (List.mem_cons.not.1 hk)
      (congrFun oneCaStep_bundles k).trans ((Function.update_of_ne hki ..).trans
        (hinv.bundle_unvisited k hkvis)),
    hstep_bun (P := fun _ b => b.Nonempty)
      (hb_cases.elim (fun h => (hbNew.trans h).symm ▸ hinv.bundle_nonempty i) fun ⟨_, _, hval⟩ =>
        hval.1) hinv.bundle_nonempty,
    hstep_bun (P := fun _ b => b = Finset.univ ∨ b.card ≤ Nat.sqrt (Fintype.card M))
      (hb_cases.elim (fun h => (hbNew.trans h).symm ▸ hinv.bundle_dichotomy i)
        fun ⟨_, _, _, _, hc⟩ => Or.inr hc) hinv.bundle_dichotomy,
    fun k hk => by
      rw [oneCaStep_bundles]
      change k ∈ OneCaCand.g.get (oneCaStep σ past st acc i) at hk
      rw [oneCaStep_cand] at hk
      by_cases hkG : k ∈ acc.gSet
      · exact (Function.update_of_ne (fun h : k = i => hi_fresh (h ▸ hg_vis hkG))
          bNew acc.bundles).symm ▸ hinv.g_small k hkG
      · obtain rfl := (Finset.mem_insert.1 ((oneCaAdmit_bounds ..).2 hk)).resolve_right hkG
        exact (Function.update_self k bNew acc.bundles).symm ▸
          (((self_mem_oneCaAdmit ..).1 hk).resolve_left hkG).1,
    fun k hk hcardM hltM => by
      rw [oneCaStep_bundles] at hltM
      rcases List.mem_cons.1 hk with rfl | hkvis
      · rw [Function.update_self] at hltM
        exact hb_cases.elim
          (fun h => absurd hcardM (hinv.bundle_unvisited k hi_fresh ▸ h ▸ hltM.ne))
          fun ⟨_, _, _, hsub, hcard⟩ => (self_mem_oneCaStep .g fun h => hi_fresh (hg_vis h)).2
            ⟨hcard, hsub.trans Finset.inter_subset_left⟩
      · exact oneCaStep_cand_sub .g (hinv.g_first_shrink k hkvis hcardM
          (Function.update_of_ne (fun h : k = i => hi_fresh (h ▸ hkvis)) bNew acc.bundles ▸ hltM))⟩

private theorem oneCaFold_preserves_inv {active : Finset N} {iMax : N} (rem visited : List N)
    (acc : OneCaAcc N M) (hinv : OneCaFoldInv st active iMax visited acc)
    (hnodup : rem.Nodup) (hact : ∀ x ∈ rem, x ∈ active) (hdisj : ∀ x ∈ rem, x ∉ visited)
    (hiMax_vis : (visited ≠ [] → iMax ∈ visited) ∧
      (visited = [] → rem ≠ [] → rem.head? = some iMax)) :
    OneCaFoldInv st active iMax (rem.reverse ++ visited) (rem.foldl (oneCaStep σ past st) acc) := by
  induction rem generalizing visited acc with
  | nil => simpa only [List.reverse_nil, List.nil_append, List.foldl_nil] using hinv
  | cons a tl ih =>
    obtain ⟨ha_not_tl, htl_nodup⟩ := List.nodup_cons.1 hnodup
    exact (by simp only [List.reverse_cons, List.append_assoc, List.singleton_append] :
        (a :: tl).reverse ++ visited = tl.reverse ++ (a :: visited)) ▸
      ih (a :: visited) (oneCaStep σ past st acc a)
        (oneCaStep_preserves_inv hinv (hact a List.mem_cons_self)
          (hdisj a List.mem_cons_self) hiMax_vis.1) htl_nodup
        (fun x hx => hact x (List.mem_cons_of_mem a hx))
        (fun x hx hxmem => (List.mem_cons.1 hxmem).elim (fun h => ha_not_tl (h ▸ hx))
          (hdisj x (List.mem_cons_of_mem a hx)))
        ⟨fun _ => if hnil : visited = [] then
            Option.some.inj (hiMax_vis.2 hnil (List.cons_ne_nil a tl)) ▸ List.mem_cons_self
          else List.mem_cons_of_mem a (hiMax_vis.1 hnil), fun h => (List.cons_ne_nil _ _ h).elim⟩

end StepLemmas

end OneCaStepHelpers

section OneCaRunProofs

variable {N M : Type*} [Fintype N] [LinearOrder N] [Fintype M] [DecidableEq M]

private theorem oneCaRunAcc_eq_foldl {σ : N → OneCaStrategy N M} {past : List (WrapperState N M)}
    {st : WrapperState N M} {iMax : N} {tl : List N}
    (hord : (Finset.univ.filter fun i => 0 < st.val i).sort (oneCaRel st.val) = iMax :: tl) :
    oneCaRunAcc σ past st =
      (iMax :: tl).foldl (oneCaStep σ past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩ := by
  dsimp only [oneCaRunAcc]
  rw [hord]

omit [LinearOrder N] [DecidableEq M] in
private theorem oneCaFoldInv_init {st : WrapperState N M} {iMax : N}
    (hlos : ∀ i, i ∈ st.losers ↔ st.val i = 0) (hst : OneCaStateInv st)
    (hiMax_act : iMax ∈ Finset.univ.filter fun i => 0 < st.val i) :
    OneCaFoldInv st (Finset.univ.filter fun i => 0 < st.val i) iMax []
      ⟨st.winners, {iMax}, ∅, st.bundle⟩ where
  cand c := ⟨by
      cases c
      exacts [fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k,
          Nat.pos_of_ne_zero (mt (hlos k).2 (Finset.disjoint_left.1 hst.disj hk))⟩,
        Finset.singleton_subset_iff.2 hiMax_act, Finset.empty_subset _],
    Subset.rfl, fun _ => Or.inl, by
      cases c
      exacts [hst.pw, by simp only [OneCaCand.get, Finset.coe_singleton,
          Set.pairwiseDisjoint_singleton],
        by simp only [OneCaCand.get, Finset.coe_empty, Set.pairwiseDisjoint_empty]],
    fun _ hk => absurd hk List.not_mem_nil⟩
  bundle_sub _ := Subset.rfl
  bundle_unvisited _ _ := rfl
  bundle_nonempty := hst.nonempty
  bundle_dichotomy := hst.dichotomy
  g_small _ hk := absurd hk (Finset.notMem_empty _)
  g_first_shrink _ hk := absurd hk List.not_mem_nil

private structure OneCaRunInv (σ : N → OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) : Prop where
  m_val_ge : ∀ k, 0 < st.val k → st.val k ≤ ∑ l ∈ (oneCaRunAcc σ past st).mSet, st.val l
  bundle_sub : ∀ k, (oneCaRunAcc σ past st).bundles k ⊆ st.bundle k
  bundle_nonempty : ∀ k, ((oneCaRunAcc σ past st).bundles k).Nonempty
  bundle_dichotomy : ∀ k, (oneCaRunAcc σ past st).bundles k = Finset.univ ∨
    ((oneCaRunAcc σ past st).bundles k).card ≤ Nat.sqrt (Fintype.card M)
  g_pw : ((oneCaRunAcc σ past st).gSet : Set N).PairwiseDisjoint (oneCaRunAcc σ past st).bundles
  g_small : ∀ k ∈ (oneCaRunAcc σ past st).gSet,
    ((oneCaRunAcc σ past st).bundles k).card ≤ Nat.sqrt (Fintype.card M)
  g_first_shrink : ∀ k, (st.bundle k).card = Fintype.card M →
    ((oneCaRunAcc σ past st).bundles k).card < Fintype.card M → k ∈ (oneCaRunAcc σ past st).gSet
  pw : (oneCaSelectBest st.val (oneCaRunAcc σ past st) : Set N).PairwiseDisjoint
    (oneCaRunAcc σ past st).bundles
  disj : Disjoint (oneCaSelectBest st.val (oneCaRunAcc σ past st)) st.losers
  pareto : ∀ i, i ∉ oneCaSelectBest st.val (oneCaRunAcc σ past st) ∪ st.losers →
    ∃ l ∈ oneCaSelectBest st.val (oneCaRunAcc σ past st),
      ¬ Disjoint ((oneCaRunAcc σ past st).bundles i) ((oneCaRunAcc σ past st).bundles l)
  imp : ∑ i ∈ st.winners, st.val i ≤
    ∑ i ∈ oneCaSelectBest st.val (oneCaRunAcc σ past st), st.val i

private theorem oneCaRunAcc_inv {σ : N → OneCaStrategy N M}
    {past : List (WrapperState N M)} {st : WrapperState N M}
    (hlos : ∀ i, i ∈ st.losers ↔ st.val i = 0) (hst : OneCaStateInv st)
    (hnotT : st.winners ∪ st.losers ≠ Finset.univ) : OneCaRunInv σ past st := by
  set active := Finset.univ.filter fun i => 0 < st.val i
  have hact_ne : active.Nonempty := Finset.ne_empty_iff_nonempty.1 fun hemp =>
    hnotT (Finset.eq_univ_iff_forall.2 fun i => Finset.mem_union_right _ ((hlos i).2 <|
      by_contra fun hnz => Finset.notMem_empty i
        (hemp ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hnz⟩)))
  obtain ⟨iMax, tl, hord⟩ := List.exists_cons_of_ne_nil (l := active.sort (oneCaRel st.val))
    fun h => List.not_mem_nil (h ▸ (Finset.mem_sort (oneCaRel st.val)).2 hact_ne.choose_spec)
  have hmem_iff (x : N) : x ∈ iMax :: tl ↔ x ∈ active := by rw [← hord, Finset.mem_sort]
  have hiMax_act : iMax ∈ active := (hmem_iff iMax).1 List.mem_cons_self
  have hfold_inv := oneCaFold_preserves_inv (σ := σ) (past := past) (iMax :: tl) []
    ⟨st.winners, {iMax}, ∅, st.bundle⟩ (oneCaFoldInv_init hlos hst hiMax_act)
    (hord ▸ active.sort_nodup (oneCaRel st.val)) (fun x hx => (hmem_iff x).1 hx)
    (fun _ _ => List.not_mem_nil) ⟨fun h => (h rfl).elim, fun _ _ => rfl⟩
  rw [List.append_nil, ← oneCaRunAcc_eq_foldl hord] at hfold_inv
  obtain ⟨⟨c, hc⟩, hge⟩ := oneCaSelectBest_props st.val (oneCaRunAcc σ past st)
  have hm_self := (hfold_inv.cand .m).init_sub (Finset.mem_singleton_self iMax)
  have hWout_ne : (oneCaSelectBest st.val (oneCaRunAcc σ past st)).Nonempty :=
    Finset.nonempty_of_ne_empty fun h =>
      (lt_of_lt_of_le (Finset.mem_filter.1 hiMax_act).2
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm_self).trans (hge .m))).ne
        (by simp only [h, Finset.sum_empty])
  exact ⟨fun k hk =>
      ((List.mem_cons.1 ((hmem_iff k).2 (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩))).elim
        (fun h => le_of_eq (congrArg st.val h)) fun hktl =>
          ((List.pairwise_cons.1 (hord ▸ active.pairwise_sort (oneCaRel st.val))).1 k hktl).elim
            Nat.le_of_lt fun h => h.1.le).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm_self),
    hfold_inv.bundle_sub, hfold_inv.bundle_nonempty, hfold_inv.bundle_dichotomy,
    (hfold_inv.cand .g).pw, hfold_inv.g_small,
    fun k heq hlt => hfold_inv.g_first_shrink k
      (by_contra fun hnot => hlt.ne (hfold_inv.bundle_unvisited k hnot ▸ heq)) heq hlt,
    hc.symm ▸ (hfold_inv.cand c).pw,
    Finset.disjoint_left.2 fun k hk hkL =>
      (Finset.mem_filter.1 ((hfold_inv.cand c).sub_active (hc ▸ hk))).2.ne' ((hlos k).1 hkL),
    fun i hi =>
      (hfold_inv.bundle_dichotomy i).elim
        (fun huniv =>
          let ⟨l, hl⟩ := hWout_ne
          let ⟨x, hx⟩ := hfold_inv.bundle_nonempty l
          ⟨l, hl, fun hd => Finset.disjoint_left.1 hd (huniv ▸ Finset.mem_univ x) hx⟩)
        fun hsmall => hc.symm ▸ (hfold_inv.cand c).pareto i (List.mem_reverse.2 ((hmem_iff i).2
          (Finset.mem_filter.2 ⟨Finset.mem_univ i,
            Nat.pos_of_ne_zero (mt (hlos i).2 (Finset.notMem_union.1 hi).2)⟩)))
          (hc ▸ (Finset.notMem_union.1 hi).1) hsmall,
    (Finset.sum_le_sum_of_subset (hfold_inv.cand .w).init_sub).trans (hge .w)⟩

private structure OneCaSplit (σ : N → OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) (i : N) where
  pre : List N
  suf : List N
  iMax : N
  accBefore : OneCaAcc N M
  acc_def : accBefore = pre.foldl (oneCaStep σ past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩
  i_not_pre : i ∉ pre
  i_not_suf : i ∉ suf
  w_sub : st.winners ⊆ accBefore.wSet
  bi_eq : accBefore.bundles i = st.bundle i
  run_eq : ∀ σ', oneCaRunAcc σ' past st =
    suf.foldl (oneCaStep σ' past st)
      (oneCaStep σ' past st (pre.foldl (oneCaStep σ' past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩) i)
  step_cand_sub : ∀ c : OneCaCand,
    c.get (oneCaStep σ past st accBefore i) ⊆ c.get (oneCaRunAcc σ past st)
  bun_end : (oneCaRunAcc σ past st).bundles i = (oneCaStep σ past st accBefore i).bundles i
  g_before : ∀ k ∈ accBefore.gSet,
    (oneCaRunAcc σ past st).bundles k = accBefore.bundles k ∧ st.val i ≤ st.val k
  not_cand : ∀ c : OneCaCand,
    i ∉ c.get (oneCaStep σ past st accBefore i) → i ∉ c.get (oneCaRunAcc σ past st)

private theorem oneCaRunAcc_split_at {σ : N → OneCaStrategy N M}
    {past : List (WrapperState N M)} {st : WrapperState N M} {i : N} (hi_pos : 0 < st.val i) :
    Nonempty (OneCaSplit σ past st i) := by
  set active := Finset.univ.filter fun k => 0 < st.val k
  have hi_mem : i ∈ active.sort (oneCaRel st.val) :=
    (Finset.mem_sort _).2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_pos⟩)
  obtain ⟨iMax, tl, hord⟩ := List.exists_cons_of_ne_nil (l := active.sort (oneCaRel st.val))
    fun h => List.not_mem_nil (h ▸ hi_mem)
  obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hi_mem
  have hnodup : (pre ++ i :: suf).Nodup := hsplit ▸ active.sort_nodup (oneCaRel st.val)
  have hi_not_suf : i ∉ suf := (List.nodup_cons.1 hnodup.of_append_right).1
  have hi_not_pre : i ∉ pre := fun h => List.disjoint_of_nodup_append hnodup h List.mem_cons_self
  obtain ⟨_, _, hpair_cross⟩ := List.pairwise_append.1
    (hsplit ▸ active.pairwise_sort (oneCaRel st.val))
  set initAcc : OneCaAcc N M := ⟨st.winners, {iMax}, ∅, st.bundle⟩
  set accBefore := pre.foldl (oneCaStep σ past st) initAcc
  obtain ⟨hsub_p, hbun_p, hnot_p⟩ := oneCaFold_frame (σ := σ) (past := past) pre initAcc
  obtain ⟨hsub_s, hbun_s, hnot_s⟩ := oneCaFold_frame suf (oneCaStep σ past st accBefore i)
  have hrun_eq (σ' : N → OneCaStrategy N M) : oneCaRunAcc σ' past st =
      suf.foldl (oneCaStep σ' past st)
        (oneCaStep σ' past st (pre.foldl (oneCaStep σ' past st) initAcc) i) := by
    rw [oneCaRunAcc_eq_foldl hord, hord.symm.trans hsplit, List.foldl_append, List.foldl_cons]
  exact ⟨⟨pre, suf, iMax, accBefore, rfl, hi_not_pre, hi_not_suf, hsub_p .w, hbun_p i hi_not_pre,
    hrun_eq, fun c => hrun_eq σ ▸ hsub_s c, hrun_eq σ ▸ hbun_s i hi_not_suf,
    fun k hk =>
      let hkp : k ∈ pre := by_contra fun hnp => hnot_p .g k hnp (Finset.notMem_empty k) hk
      ⟨by rw [hrun_eq σ, hbun_s k fun h =>
              List.disjoint_of_nodup_append hnodup hkp (List.mem_cons_of_mem i h),
            oneCaStep_bundles]
          exact Function.update_of_ne (fun h : k = i => hi_not_pre (h ▸ hkp)) ..,
        (hpair_cross k hkp i List.mem_cons_self).elim Nat.le_of_lt fun h => h.1.le⟩,
    fun c h => hrun_eq σ ▸ hnot_s c i hi_not_suf h⟩⟩

private theorem oneCaStateInv_of_run [Nonempty M] (σ : N → OneCaStrategy N M) (j : ℕ) :
    OneCaStateInv (wrapperState oneCaProc σ j) :=
  wrapperState_ind (P := oneCaProc) (σ := σ) (Q := OneCaStateInv)
    ⟨Finset.disjoint_empty_left _, by simp only [initState, Finset.coe_empty,
      Set.pairwiseDisjoint_empty], fun _ => Finset.univ_nonempty, fun _ => Or.inl rfl⟩
    (fun m ht ih =>
      let r := oneCaRunAcc_inv (σ := σ) (past := wrapperPast oneCaProc σ m)
        (mem_losers_iff_val_eq_zero oneCaProc σ m) ih ht
      ⟨disjoint_succ_winners_losers ht r.disj,
        wrapperState_succ_winners ht ▸ wrapperState_succ_bundle ht ▸ r.pw,
        wrapperState_succ_bundle ht ▸ r.bundle_nonempty,
        wrapperState_succ_bundle ht ▸ r.bundle_dichotomy⟩) j

private theorem oneCaProc_runInv [Nonempty M] (σ : N → OneCaStrategy N M) {j : ℕ}
    (hnotT : ¬ TerminatedAt oneCaProc σ j) :
    OneCaRunInv σ (wrapperPast oneCaProc σ j) (wrapperState oneCaProc σ j) :=
  oneCaRunAcc_inv (mem_losers_iff_val_eq_zero oneCaProc σ j) (oneCaStateInv_of_run σ j) hnotT

private theorem oneCaProc_isProperOn [Nonempty M] (σ : N → OneCaStrategy N M) :
    (oneCaProc (N := N) (M := M)).IsProperOn σ := fun _ hnotT =>
  let r := oneCaProc_runInv σ hnotT
  ⟨r.pw, r.disj, r.pareto, r.bundle_sub⟩

private theorem oneCaProc_hasImprovementOn [Nonempty M] (σ : N → OneCaStrategy N M) :
    (oneCaProc (N := N) (M := M)).HasImprovementOn σ := fun _ hnotT =>
  (oneCaProc_runInv σ hnotT).imp

private theorem oneCaProc_bundle_prop_of_shrink {σ : N → OneCaStrategy N M} {i : N}
    {Q : Finset M → Prop} (hinit : Q Finset.univ)
    (hshrink : ∀ view b, (σ i).shrink view = some b →
      IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b → Q b) (j : ℕ) :
    Q ((wrapperState oneCaProc σ j).bundle i) :=
  wrapperState_ind (P := oneCaProc) (σ := σ) (Q := fun st => Q (st.bundle i)) hinit
    (fun m ht ih => by
      rw [wrapperState_succ_bundle ht]
      set past := wrapperPast oneCaProc σ m
      set st := wrapperState oneCaProc σ m
      change Q ((oneCaRunAcc σ past st).bundles i)
      by_cases hpos : 0 < st.val i
      · obtain ⟨sp⟩ := oneCaRunAcc_split_at (σ := σ) (past := past) hpos
        rw [sp.bun_end, oneCaStep_bundles, Function.update_self]
        exact (oneCaPickBundle_cases (σ := σ) (past := past) (st := st) (acc := sp.accBefore)).elim
          (fun h => h.symm ▸ sp.bi_eq.symm ▸ ih)
          fun ⟨_, hsh, hval⟩ => hshrink _ _ hsh (sp.bi_eq ▸ hval)
      · dsimp only [oneCaRunAcc]
        cases hord : (Finset.univ.filter fun k => 0 < st.val k).sort (oneCaRel st.val) with
        | nil => exact ih
        | cons iMax tl =>
          exact (oneCaFold_frame (σ := σ) (past := past) (iMax :: tl)
              ⟨st.winners, {iMax}, ∅, st.bundle⟩).2.1 i (fun h => hpos
              (Finset.mem_filter.1 ((Finset.mem_sort (oneCaRel st.val)).1 (hord.symm ▸ h))).2) ▸ ih)
    j

private structure OneCaStratInv (σ : N → OneCaStrategy N M) (p : SingleValuePlayer M)
    (i : N) : Prop where
  desired : ∀ j, (wrapperState oneCaProc σ j).bundle i ∈ p.desired
  val_le : ∀ j, ((wrapperState oneCaProc σ j).val i : ℝ) ≤ p.value
  retire_ge : ∀ j, i ∈ retiredAt oneCaProc σ j →
    p.value / 2 ≤ ((wrapperState oneCaProc σ j).val i : ℝ)

private theorem oneCaStrategyClass_invariants {σ : N → OneCaStrategy N M}
    {i : N} {p : SingleValuePlayer M} (hσ : σ i ∈ oneCaStrategyClass p i) :
    OneCaStratInv σ p i := by
  obtain ⟨hsh, _, hdub⟩ := hσ
  exact ⟨oneCaProc_bundle_prop_of_shrink p.univ_mem hsh,
    val_le_of_not_double_above p.one_le_value fun past st' W' s' h => (hdub past st' W' s').1 h,
    fun _ hi => half_le_val_of_retiredAt (fun past st' W' s' h => (hdub past st' W' s').2 h) hi⟩

private theorem oneCaRunAcc_diff_at_player {σ₁ σ₂ : N → OneCaStrategy N M}
    {past : List (WrapperState N M)} {st : WrapperState N M} {i : N}
    (hagree : ∀ k ≠ i, σ₁ k = σ₂ k) (hne : oneCaRunAcc σ₁ past st ≠ oneCaRunAcc σ₂ past st) :
    0 < st.val i ∧ i ∉ st.winners ∧
      ∃ sp : OneCaSplit σ₁ past st i,
        oneCaPickBundle σ₁ past st sp.accBefore i ≠ oneCaPickBundle σ₂ past st sp.accBefore i := by
  have hfold_agree (xs : List N) (acc : OneCaAcc N M) (hni : i ∉ xs) :
      xs.foldl (oneCaStep σ₁ past st) acc = xs.foldl (oneCaStep σ₂ past st) acc :=
    List.foldl_ext _ _ _ fun _ a ha => by
      simp only [oneCaStep, oneCaPickBundle, hagree a fun h => hni (h ▸ ha)]
  have hi_pos : 0 < st.val i := by_contra fun h0 => hne <| by
    simp only [oneCaRunAcc]
    cases hord : (Finset.univ.filter fun k => 0 < st.val k).sort (oneCaRel st.val) with
    | nil => rfl
    | cons iMax tl =>
      refine hfold_agree (iMax :: tl) _ fun h => h0 ?_
      rw [← hord, Finset.mem_sort, Finset.mem_filter] at h
      exact h.2
  obtain ⟨sp⟩ := oneCaRunAcc_split_at (σ := σ₁) (past := past) hi_pos
  have hpick_ne : oneCaPickBundle σ₁ past st sp.accBefore i ≠
      oneCaPickBundle σ₂ past st sp.accBefore i := fun hpick => hne <| by
    rw [sp.run_eq σ₁, sp.run_eq σ₂, ← hfold_agree sp.pre _ sp.i_not_pre, ← sp.acc_def,
      show oneCaStep σ₁ past st sp.accBefore i = oneCaStep σ₂ past st sp.accBefore i by
        simp only [oneCaStep, hpick]]
    exact hfold_agree sp.suf _ sp.i_not_suf
  exact ⟨hi_pos, fun hW =>
    hpick_ne (by simp only [oneCaPickBundle, show i ∈ st.winners from hW, ↓reduceIte]),
    sp, hpick_ne⟩

/-! ### Main Theorems for `1-CA-PROC` -/

/-- `1-CA-PROC` satisfies the first-time shrink property along every profile ([Lavi2007],
§12.5, p. 326). -/
theorem oneCaProc_hasFirstTimeShrinkOn [Nonempty M] (σ : N → OneCaStrategy N M) :
    (oneCaProc (N := N) (M := M)).HasFirstTimeShrinkOn σ := by
  intro _ hnotT _ _ hne h1eq h1lt h2eq h2lt
  have r := oneCaProc_runInv σ hnotT
  rw [wrapperState_succ_bundle hnotT] at h1lt h2lt ⊢
  exact r.g_pw (r.g_first_shrink _ h1eq h1lt) (r.g_first_shrink _ h2eq h2lt) hne

/-- Intermediate very-weak-dominance step toward [Lavi2007], §12.5 (p. 325; reflexive
`VeryWeaklyDominates`, noncomputable `Classical.choose`, `#7789`). -/
theorem dominateOneCaStrategy_veryWeaklyDominates [Nonempty M] (p : SingleValuePlayer M) (i : N)
    (st : OneCaStrategy N M) :
    (oneCaProc (N := N) (M := M)).VeryWeaklyDominates p i (dominateOneCaStrategy p i st) st :=
  fun σ => by
    set σ₁ := Function.update σ i st
    set σ₂ := Function.update σ i (dominateOneCaStrategy p i st)
    have hagree (k) (hk : k ≠ i) : σ₁ k = σ₂ k := by simp only [σ₁, σ₂, Function.update_of_ne hk]
    have hinv₂ := oneCaStrategyClass_invariants (show σ₂ i ∈ oneCaStrategyClass p i by
      simpa only [σ₂, Function.update_self] using dominateOneCaStrategy_mem p i st)
    refine utility_le_of_first_divergence
      (utility_nonneg_of_desired_of_val_le p hinv₂.desired hinv₂.val_le)
      fun j hj_eq hm_ne hnotT₁ => ?_
    set past := wrapperPast oneCaProc σ₁ j
    set cur := wrapperState oneCaProc σ₁ j
    have hproper₁ := oneCaProc_isProperOn σ₁
    by_cases hproc_eq : oneCaRunAcc σ₁ past cur = oneCaRunAcc σ₂ past cur
    · refine utility_le_zero_of_step_divergence hagree hproper₁ hj_eq hm_ne hnotT₁
        (congrArg (fun a => (oneCaSelectBest cur.val a, a.bundles)) hproc_eq) fun hch hdom => ?_
      simp only [wrapperChoose, oneCaProc_chooseDouble, σ₁, Function.update_self] at hch
      simp only [oneCaProc_chooseDouble, σ₂, Function.update_self, dominateOneCaStrategy] at hdom
      split_ifs at hdom with hgt _
      exacts [hgt.le, Bool.noConfusion (hch.symm.trans hdom)]
    obtain ⟨hi_pos, hiNotW, sp, hpick_ne⟩ := oneCaRunAcc_diff_at_player hagree hproc_eq
    let view : OneCaShrinkView N M := ⟨past, cur, sp.accBefore.wSet, sp.accBefore.mSet,
      sp.accBefore.gSet, sp.accBefore.bundles⟩
    rcases Classical.em (∃ b, st.shrink view = some b ∧
        IsValidShrink sp.accBefore.gSet sp.accBefore.bundles (cur.bundle i) b)
      with ⟨b, hsh, hval⟩ | hex
    · have hpick₁ := oneCaPickBundle_of_valid hiNotW
        (show (σ₁ i).shrink view = some b by simpa only [σ₁, Function.update_self] using hsh)
        (sp.bi_eq.symm ▸ hval)
      by_cases hbD : b ∈ p.desired
      · exact (hpick_ne <| hpick₁.trans (oneCaPickBundle_of_valid hiNotW (by
          simp only [σ₂, Function.update_self, dominateOneCaStrategy, view, hsh, hval, hbD,
            and_self, ↓reduceIte]) (sp.bi_eq.symm ▸ hval)).symm).elim
      · exact utility_le_zero_of_winner fun hT₁ _ => (p.eval_of_not_mem fun hmem => hbD
          (p.upward_closed hmem (((congrFun (wrapperState_succ_bundle hnotT₁) i).trans <|
            sp.bun_end.trans <| (congrFun oneCaStep_bundles i).trans <|
            (Function.update_self ..).trans hpick₁) ▸ bundle_subset_of_isProperOn hproper₁
            (succ_le_termRound_of_not_terminatedAt hT₁ hnotT₁) i))).symm ▸ Nat.cast_nonneg _
    push Not at hex
    have hsilent : oneCaPickBundle σ₁ past cur sp.accBefore i = cur.bundle i :=
      (oneCaPickBundle_of_not_valid fun _ b hsh hval =>
        hex b (by simpa only [σ₁, Function.update_self] using hsh) (sp.bi_eq ▸ hval)).trans sp.bi_eq
    obtain ⟨hval_half, hnotC, hnotFree⟩ := (isLoserIfSilent_iff_cand p i past cur sp.accBefore).1 <|
      by_contra fun (hnotLis : ¬ IsLoserIfSilent p i view) => hpick_ne <| hsilent.trans <|
        ((oneCaPickBundle_of_not_valid fun _ _ hsh _ => by
          rw [show σ₂ i = dominateOneCaStrategy p i st from Function.update_self ..] at hsh
          change (dominateOneCaStrategy p i st).shrink view = some _ at hsh
          simp only [dominateOneCaStrategy, hnotLis, ↓reduceIte] at hsh
          cases h : st.shrink view with
          | none => simp only [h, reduceCtorEq] at hsh
          | some b₀ =>
            simp only [h] at hsh
            split_ifs at hsh with hgood
            exact hex b₀ h hgood.1).trans sp.bi_eq).symm
    obtain ⟨c, hc⟩ := (oneCaSelectBest_props cur.val (oneCaRunAcc σ₁ past cur)).1
    exact utility_le_zero_of_active_nonwinner hproper₁ p hnotT₁ (Finset.notMem_union.2
      ⟨show i ∉ oneCaSelectBest cur.val (oneCaRunAcc σ₁ past cur) from hc.symm ▸
          sp.not_cand c ((self_mem_oneCaStep c (hnotC c)).not.2 (hsilent.symm ▸ hnotFree c)),
        fun hL => hi_pos.ne' ((mem_losers_iff_val_eq_zero oneCaProc σ₁ j i).1 hL)⟩)
      fun _ => by linarith

omit [Fintype N] [LinearOrder N] [DecidableEq M] in
private theorem card_large_bundles_le_sqrt (S : Finset N) {alloc : N → Finset M}
    (hfeas : IsFeasibleAlloc alloc)
    (hlarge : ∀ i ∈ S, ¬ (alloc i).card ≤ Nat.sqrt (Fintype.card M)) :
    S.card ≤ Nat.sqrt (Fintype.card M) := by
  classical
  have hcard : S.card * (Nat.sqrt (Fintype.card M) + 1) ≤ Fintype.card M :=
    (Finset.card_nsmul_le_sum S _ _ fun i hi => not_le.1 (hlarge i hi)).trans
      ((Finset.card_biUnion fun _ _ _ _ hne => hfeas hne).symm.trans_le (Finset.card_le_univ _))
  exact le_of_not_gt fun h =>
    (Nat.lt_succ_sqrt (Fintype.card M)).not_ge ((Nat.mul_le_mul_right _ h).trans hcard)

private theorem oneCa_small_blocked_by_greedy {players : N → SingleValuePlayer M}
    {σ : N → OneCaStrategy N M} (hσ : ∀ i, σ i ∈ oneCaStrategyClass (players i) i)
    {j : ℕ} {alloc : N → Finset M} {i : N} (hiRet : i ∈ retiredAt oneCaProc σ j)
    (hiDes : alloc i ∈ (players i).desired)
    (hiSub : alloc i ⊆ (wrapperState oneCaProc σ j).bundle i)
    (hsmall : (alloc i).card ≤ Nat.sqrt (Fintype.card M))
    (hnotAcc : ∀ c : OneCaCand,
      i ∉ c.get (oneCaRunAcc σ (wrapperPast oneCaProc σ j) (wrapperState oneCaProc σ j))) :
    let acc := oneCaRunAcc σ (wrapperPast oneCaProc σ j) (wrapperState oneCaProc σ j)
    ∃ k ∈ acc.gSet, ¬ Disjoint (alloc i) (acc.bundles k) ∧
      (wrapperState oneCaProc σ j).val i ≤ (wrapperState oneCaProc σ j).val k := by
  set past := wrapperPast oneCaProc σ j
  set st := wrapperState oneCaProc σ j
  obtain ⟨sp⟩ := oneCaRunAcc_split_at (σ := σ) (past := past) (Nat.pos_of_ne_zero
    (mt (mem_losers_iff_val_eq_zero oneCaProc σ j i).2 (Finset.mem_sdiff.1 hiRet).2))
  have hcand_sub (c : OneCaCand) : c.get sp.accBefore ⊆ c.get (oneCaRunAcc σ past st) :=
    (oneCaStep_cand_sub c).trans (sp.step_cand_sub c)
  have hnotC (c : OneCaCand) : i ∉ c.get sp.accBefore := fun h => hnotAcc c (hcand_sub c h)
  have hb_sub : oneCaPickBundle σ past st sp.accBefore i ⊆ st.bundle i :=
    sp.bi_eq ▸ oneCaPickBundle_subset
  have hlis := (isLoserIfSilent_iff_cand (players i) i past st sp.accBefore).2
    ⟨(oneCaStrategyClass_invariants (hσ i)).retire_ge j hiRet, hnotC, fun c ⟨hcard_st, hfree⟩ =>
      hnotAcc c (sp.step_cand_sub c ((self_mem_oneCaStep c (hnotC c)).2
        ⟨(Finset.card_le_card hb_sub).trans hcard_st, hb_sub.trans hfree⟩))⟩
  obtain ⟨_, hforced, _⟩ := hσ i
  have hnf : ¬ alloc i ⊆ freeItems sp.accBefore.gSet sp.accBefore.bundles := fun hf => by
    obtain ⟨b, hsh, hval_b, _⟩ := hforced _ hlis
      ⟨alloc i, ⟨(players i).nonempty_of_mem hiDes, Finset.subset_inter hf hiSub, hsmall⟩, hiDes⟩
    have hpick := oneCaPickBundle_of_valid (fun h => hnotC .w (sp.w_sub h)) hsh
      (sp.bi_eq.symm ▸ hval_b)
    obtain ⟨_, hsub_b, hcard_b⟩ := hval_b
    exact hnotAcc .g (sp.step_cand_sub .g ((self_mem_oneCaStep .g (hnotC .g)).2
      (hpick ▸ ⟨hcard_b, hsub_b.trans Finset.inter_subset_left⟩)))
  obtain ⟨k, hkG0, hnd⟩ := by simpa only [subset_freeItems_iff, not_forall] using hnf
  obtain ⟨hbun, hle⟩ := sp.g_before k hkG0
  exact ⟨k, hcand_sub .g hkG0, hbun.symm ▸ hnd, hle⟩

omit [Fintype N] [LinearOrder N] [DecidableEq M] in
private theorem sum_charged_le_sqrt_mul {S G : Finset N} {alloc gBun : N → Finset M} {v : N → ℕ}
    (hfeas : IsFeasibleAlloc alloc) (hg_small : ∀ k ∈ G, (gBun k).card ≤ Nat.sqrt (Fintype.card M))
    (hmap : ∀ i ∈ S, ∃ k ∈ G, ¬ Disjoint (alloc i) (gBun k) ∧ v i ≤ v k) :
    ∑ i ∈ S, v i ≤ Nat.sqrt (Fintype.card M) * ∑ k ∈ G, v k := by
  classical
  choose! φ hφG hφnd hφle using hmap
  rw [← Finset.sum_fiberwise_of_maps_to hφG, Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk =>
    ((Finset.sum_le_card_nsmul _ _ (v k) fun i hi =>
      let ⟨hiS, hφk⟩ := Finset.mem_filter.1 hi
      hφk ▸ hφle i hiS).trans_eq (smul_eq_mul ..)).trans <|
    Nat.mul_le_mul_right (v k) <|
      (Finset.card_le_card_of_forall_subsingleton (s := S.filter fun i => φ i = k) (t := gBun k)
        (fun i x => x ∈ alloc i)
        (fun i hi =>
          let ⟨hiS, hφk⟩ := Finset.mem_filter.1 hi
          let ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (hφnd i hiS)
          ⟨x, hφk ▸ hx', hx⟩)
        fun _ _ _ hi₁ _ hi₂ => by_contra fun hne =>
          Finset.disjoint_left.1 (hfeas hne) hi₁.2 hi₂.2).trans (hg_small k hk)

/-- **Lemma 12.47** ([Lavi2007], §12.5, pp. 325–326): `1-CA-PROC` is a
`(3 + 2 * Real.sqrt (Fintype.card M))`-local-approximation with respect to `oneCaStrategyClass`. -/
theorem oneCaProc_isLocalApproxOn [Nonempty M] (players : N → SingleValuePlayer M) :
    (oneCaProc (N := N) (M := M)).IsLocalApproxOn players
      (fun i => oneCaStrategyClass (players i) i)
      (3 + 2 * Real.sqrt (Fintype.card M)) := by
  intro σ hσ
  have hinv_all i := oneCaStrategyClass_invariants (hσ i)
  refine ⟨oneCaProc_isProperOn σ, oneCaProc_hasImprovementOn σ, fun j hnotT => ?_,
    fun j i => (hinv_all i).desired j, fun j i => (hinv_all i).val_le j,
    fun j i hi => (hinv_all i).retire_ge j hi⟩
  classical
  set P := oneCaProc (N := N) (M := M)
  set st := wrapperState P σ j
  set acc := oneCaRunAcc σ (wrapperPast P σ j) st
  set Wout := oneCaSelectBest st.val acc
  have r := oneCaProc_runInv σ hnotT
  rw [wrapperState_succ_winners hnotT]
  obtain ⟨_, hge⟩ := oneCaSelectBest_props st.val acc
  refine optWelfareOn_le fun alloc hfeas => ?_
  set optW := (retiredAt P σ j).filter fun i =>
    alloc i ∈ restrictedDesired (fun k => (players k).desired) st.bundle i
  set m := Fintype.card M
  set rest := optW \ (acc.mSet ∪ acc.gSet ∪ acc.wSet)
  have htotal : ∑ i ∈ optW, st.val i ≤ (3 + 2 * Nat.sqrt m) * ∑ k ∈ Wout, st.val k := by
    have hu (s t) := Finset.sum_union_le_of_nonneg (s := s) (t := t) (f := st.val)
      fun _ _ => Nat.zero_le _
    have hbig : ∑ i ∈ rest.filter (fun i => ¬ (alloc i).card ≤ Nat.sqrt m), st.val i ≤
        Nat.sqrt m * ∑ k ∈ Wout, st.val k :=
      (Finset.sum_le_card_nsmul _ _ (∑ k ∈ Wout, st.val k) fun i hi =>
        (r.m_val_ge i (Nat.pos_of_ne_zero (mt (mem_losers_iff_val_eq_zero P σ j i).2
          (Finset.mem_sdiff.1 (Finset.mem_filter.1
            (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).1).1).2))).trans (hge .m)).trans
        (smul_eq_mul (rest.filter fun i => ¬ (alloc i).card ≤ Nat.sqrt m).card _ ▸
          Nat.mul_le_mul_right _
          (card_large_bundles_le_sqrt _ hfeas fun i hi => (Finset.mem_filter.1 hi).2))
    have hsmall : ∑ i ∈ rest.filter (fun i => (alloc i).card ≤ Nat.sqrt m), st.val i ≤
        Nat.sqrt m * ∑ k ∈ Wout, st.val k :=
      (sum_charged_le_sqrt_mul hfeas r.g_small fun i hi => by
        simp only [rest, optW, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
          not_or] at hi
        obtain ⟨⟨⟨hiRet, hiDes, hiSub⟩, ⟨hiNotM, hiNotG⟩, hiNotW⟩, hsm⟩ := hi
        exact oneCa_small_blocked_by_greedy hσ hiRet hiDes hiSub hsm
          fun c => by cases c <;> assumption).trans (Nat.mul_le_mul_left _ (hge .g))
    linarith [Finset.sum_filter_add_sum_filter_not rest
        (fun i => (alloc i).card ≤ Nat.sqrt m) st.val,
      Finset.sum_le_sum_of_subset (f := st.val)
        ((Finset.union_sdiff_self_eq_union (s := acc.mSet ∪ acc.gSet ∪ acc.wSet) (t := optW)).symm ▸
          Finset.subset_union_right),
      hu (acc.mSet ∪ acc.gSet ∪ acc.wSet) rest, hu (acc.mSet ∪ acc.gSet) acc.wSet,
      hu acc.mSet acc.gSet, show ∑ k ∈ acc.wSet, st.val k ≤ _ from hge .w,
      show ∑ k ∈ acc.mSet, st.val k ≤ _ from hge .m, show ∑ k ∈ acc.gSet, st.val k ≤ _ from hge .g]
  rw [welfareOn_eq_sum_filter]
  change ∑ i ∈ optW, (st.val i : ℝ) ≤ (3 + 2 * Real.sqrt m) * ∑ k ∈ Wout, (st.val k : ℝ)
  have hsq : (Nat.sqrt m : ℝ) ≤ Real.sqrt m := Real.nat_sqrt_le_real_sqrt
  exact (by exact_mod_cast htotal : ∑ i ∈ optW, (st.val i : ℝ) ≤
      (3 + 2 * (Nat.sqrt m : ℝ)) * ∑ k ∈ Wout, (st.val k : ℝ)).trans (by gcongr)

/-- Intermediate very-weak-dominance step toward [Lavi2007], Theorem 12.51 (§12.5, p. 327;
establishes `IsVeryWeaklyDominatedClassImpl` rather than genuine `IsUndominatedImpl`, `#7789`). -/
theorem oneCaProc_isVeryWeaklyDominatedClassImpl [Nonempty M] (players : N → SingleValuePlayer M)
    {v_max : ℝ} (hval_le : ∀ i, (players i).value ≤ v_max) :
    (oneCaProc (N := N) (M := M)).IsVeryWeaklyDominatedClassImpl players
      (fun i => oneCaStrategyClass (players i) i)
      (1 + 2 * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 2) *
        (3 + 2 * Real.sqrt (Fintype.card M))) :=
  ⟨fun σ hσ => (oneCaProc (N := N) (M := M)).optWelfare_le_of_firstTimeShrink
      oneCaProc_initBundle (oneCaProc_isLocalApproxOn players) (by positivity)
      (oneCaProc_hasFirstTimeShrinkOn σ) hval_le hσ,
    fun i st => ⟨dominateOneCaStrategy (players i) i st,
      dominateOneCaStrategy_mem (players i) i st,
      dominateOneCaStrategy_veryWeaklyDominates (players i) i st⟩⟩

end OneCaRunProofs

private theorem silent_isUndominated_unit {m : ℕ} [Nonempty (Fin m)]
    (p : SingleValuePlayer (Fin m)) (hp : p.value = 1) (i : Fin m) :
    (oneCaProc (N := Fin m) (M := Fin m)).IsUndominated p i
      ⟨fun _ => none, fun _ _ _ _ => false⟩ :=
  WrapperProc.IsDominantStrategy.isUndominated fun st σ =>
    (utility_le_zero_of_winner fun _ hW =>
      (hp ▸ p.eval_le_value _).trans <| by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt (mem_losers_iff_val_eq_zero oneCaProc _ _ i).2
          (Finset.disjoint_left.1
            (disjoint_winners_losers_of_isProperOn (oneCaProc_isProperOn _) _) hW))).trans
      (utility_nonneg_of_desired_of_val_le p
        (oneCaProc_bundle_prop_of_shrink p.univ_mem fun _ _ h _ => by
          simp only [Function.update_self, reduceCtorEq] at h)
        (val_le_of_not_double_above p.one_le_value fun _ _ _ _ _ => by
          simp only [oneCaProc_chooseDouble, Function.update_self]))

/-- **Unit-value impossibility for `Wrapper + 1-CA-PROC` under genuine weak dominance**:
with initial bid `vᵢ⁰ = 1`, on `m ≥ 2` unit-value single-minded players, the silent strategy is
dominant (hence undominated) and yields social welfare `1` against `optWelfare = m`, refuting
`IsUndominatedImpl` for every `c < m`. -/
theorem oneCaProc_not_isUndominatedImpl_unit {m : ℕ} (hm : 2 ≤ m)
    (D : Fin m → Set (OneCaStrategy (Fin m) (Fin m))) {c : ℝ} (hc : c < (m : ℝ)) :
    let players : Fin m → SingleValuePlayer (Fin m) := fun i =>
      SingleValuePlayer.singleMinded {i} (Finset.singleton_nonempty i) 1 le_rfl
    ¬ (oneCaProc (N := Fin m) (M := Fin m)).IsUndominatedImpl players D c := by
  intro players himpl
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set P := oneCaProc (N := Fin m) (M := Fin m)
  let σSilent : Fin m → OneCaStrategy (Fin m) (Fin m) := fun _ =>
    ⟨fun _ => none, fun _ _ _ _ => false⟩
  have hnotle : ¬ (Finset.univ : Finset (Fin m)).card ≤ Nat.sqrt (Fintype.card (Fin m)) := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.le_sqrt]
    exact (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right m hm)).not_ge
  have h0notT : ¬ TerminatedAt P σSilent 0 := by
    simpa only [TerminatedAt, wrapperState, wrapperRunHist, initState, Finset.empty_union] using
      (Finset.univ_nonempty (α := Fin m)).ne_empty.symm
  obtain ⟨iMax, tl, hord⟩ := List.exists_cons_of_ne_nil
    (l := (Finset.univ.filter fun k : Fin m => 0 < (wrapperState P σSilent 0).val k).sort
      (oneCaRel (wrapperState P σSilent 0).val)) fun h =>
    List.not_mem_nil (h ▸ (Finset.mem_sort _).2
      (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨0, by omega⟩ : Fin m), Nat.zero_lt_one⟩))
  have hproc0 : wrapperProcRes P σSilent 0 = ({iMax}, fun _ => Finset.univ) := by
    have hrun0 : oneCaRunAcc σSilent [] (wrapperState P σSilent 0) =
        ⟨∅, {iMax}, ∅, fun _ => Finset.univ⟩ :=
      (oneCaRunAcc_eq_foldl hord).trans <| List.foldl_fixed' (fun _ => by
        simp only [oneCaStep, oneCaPickBundle, wrapperState, wrapperRunHist, initState, P,
          oneCaProc_initBundle, Finset.notMem_empty, ↓reduceIte, σSilent,
          Function.update_eq_self, hnotle]) _
    change (oneCaSelectBest _ (oneCaRunAcc σSilent [] _), (oneCaRunAcc σSilent [] _).bundles) = _
    rw [hrun0]
    simp only [oneCaSelectBest, wrapperState, wrapperRunHist, initState, Finset.sum_empty,
      Finset.sum_singleton, show ¬ (1 : ℕ) ≤ 0 by decide, false_and, Nat.zero_le, ↓reduceIte]
  have h1T : TerminatedAt P σSilent 1 := Finset.eq_univ_iff_forall.2 fun k =>
    (eq_or_ne k iMax).elim
      (fun h => Finset.mem_union_left _ (by
        rw [wrapperState_succ_winners h0notT, hproc0, h]
        exact Finset.mem_singleton_self _))
      fun hki => Finset.mem_union_right _ ((mem_losers_iff_val_eq_zero P σSilent 1 k).2 <| by
        rw [wrapperState_succ_val h0notT k, hproc0]
        simp only [wrapperState, wrapperRunHist, initState, Finset.union_empty,
          Finset.mem_singleton, hki, wrapperChoose, P, oneCaProc_chooseDouble, σSilent,
          Bool.false_eq_true, ↓reduceIte])
  have hJ : termRound P σSilent = 1 := Nat.le_antisymm (termRound_le_of_terminatedAt h1T)
    (succ_le_termRound_of_not_terminatedAt ⟨1, h1T⟩ h0notT)
  have hSW : P.socialWelfare σSilent players = 1 :=
    (socialWelfare_eq_sum_winners ⟨1, h1T⟩ fun k _ => by
        rw [hJ, wrapperState_succ_bundle h0notT, hproc0]
        exact (players k).univ_mem).trans (by
      rw [hJ, wrapperState_succ_winners h0notT, hproc0, Finset.sum_singleton]
      rfl)
  have hopt_ge : (m : ℝ) ≤ optWelfare players :=
    (show welfareOn Finset.univ (fun i => (players i).value) (fun i => (players i).desired)
        (fun i => {i}) = (m : ℝ) by
      classical
      simp only [welfareOn, players, SingleValuePlayer.singleMinded, Set.mem_ofPred_eq,
        Subset.rfl, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]) ▸
    welfareOn_le_optWelfareOn _ _ _ fun _ _ hab => Finset.disjoint_singleton.2 hab
  linarith [hSW ▸ (himpl.approx_of_isUndominated fun i =>
    silent_isUndominated_unit (players i) rfl i).2.2]

end Cslib.GameTheory.Mechanism.Wrapper

/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Basic

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Plain Merkle–Damgård Length-Extension Attack

This module formalizes unpadded block-level Merkle–Damgård iteration (`mdIter`, `mdEval`) over a
compression oracle `H × B → H`, and proves the non-indifferentiability lower bound against plain
(non-prefix-free) Merkle–Damgård (after [CoronDodisMalinaudPuniya2005]).

The explicit distinguisher `mdIndiffLenExtDistinguisher` samples a **uniformly random** first
block `m₁ ← U_B`, queries `h₁ ← H([m₁])`, `h₂ ← P(h₁, m₂)`, `h₂' ← H([m₁, m₂])`, and outputs
`decide (h₂ = h₂')`. Each fixed guess for `m₁` succeeds with probability `1 / |B|`, which is one
for a singleton block space. The lower bound against every `qS`-query simulator is
`1 - qS / |B| - 1 / |H|`.

## Scope

* **Unpadded block-level construction:** `mdIter iv` operates directly on block lists `List B`
  without length strengthening or padding; padding/prefix-free encodings are treated separately in
  `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD`.
* **Information-theoretic / query-bounded model:** `le_indiffAdvantage_mdIter` is an
  **unregistered query-bounded step** toward the cited endpoint theorem. The bound is positive
  exactly when `qS / |B| + 1 / |H| < 1`. For example, when `|B| = |H| = 2` and `qS = 1`, the
  bound is zero even though `qS < |B|`. The inequality holds unconditionally for
  every simulator `S` making at most `qS` ideal `F`-queries on its initial call `(h₁, m₂)` from
  `S.init` (`∀ h₁, ProbOracleComp.IsQueryBounded (S.sim (h₁, m₂) S.init) qS`, covering
  `S.QueryBounded qS` as well as stateful simulators whose per-call queries depend on history size),
  with no computational runtime bound on `S`. Likewise, `mdIndiffLenExtDistinguisher` is
  `noncomputable` and carries no machine runtime bound (only query/cost bounds `IsQueryBounded 3`
  and `CostBounded _ 4`).
* **Citation status (unregistered step):** `[CoronDodisMalinaudPuniya2005]` is cited as background
  from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not inspected locally, so
  internal theorem, section, and page locators or `CslibFrontierResults/` entries are omitted
  (tracking issue `#5293`).

## Main definitions

* `Cslib.Crypto.mdIter`, `Cslib.Crypto.mdEval`: oracle and functional Merkle–Damgård iteration.
* `Cslib.Crypto.mdIndiffLenExtDistinguisher`: randomized length-extension distinguisher.

## Main results

* `Cslib.Crypto.mdIndiffLenExtDistinguisher_isQueryBounded`,
  `Cslib.Crypto.mdIndiffLenExtDistinguisher_costBounded`: explicit query and block-cost upper
  bounds (`IsQueryBounded 3` and `CostBounded _ 4`) for `mdIndiffLenExtDistinguisher`.
* `Cslib.Crypto.mdIndiffLenExt_real_eq_pure_true`: real-world acceptance probability is `1`.
* `Cslib.Crypto.le_indiffAdvantage_mdIter`: length-extension lower bound
  `1 - qS / |B| - 1 / |H|` against any `qS`-query simulator.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-! ### Unpadded block-level Merkle–Damgård iteration -/

/-- Oracle-level unpadded Merkle–Damgård iteration starting from `iv` over a list of blocks. -/
@[expose] def mdIter {H B : Type} (iv : H) : List B → OracleComp (fun _ : H × B => H) H
  | [] => pure iv
  | b :: bs => do
    let h ← OracleComp.query (iv, b)
    mdIter h bs

/-- Deterministic Merkle–Damgård fold for a fixed compression function `f : H × B → H`. -/
@[expose] def mdEval {H B : Type} (f : H × B → H) (iv : H) (bs : List B) : H :=
  bs.foldl (fun h b => f (h, b)) iv

@[simp] theorem mdEval_nil {H B : Type} (f : H × B → H) (iv : H) : mdEval f iv [] = iv := rfl

@[simp] theorem mdEval_cons {H B : Type} (f : H × B → H) (iv : H) (b : B) (bs : List B) :
    mdEval f iv (b :: bs) = mdEval f (f (iv, b)) bs := rfl

theorem mdEval_concat {H B : Type} (f : H × B → H) (iv : H) (bs : List B) (b : B) :
    mdEval f iv (bs ++ [b]) = f (mdEval f iv bs, b) :=
  List.foldl_concat _ _ _ _

/-- Interpreting `mdIter iv bs` against a deterministic compression function `f` yields
`PMF.pure (mdEval f iv bs)`. -/
theorem interpret_mdIter_pure {H B : Type} (f : H × B → H) (iv : H) (bs : List B) :
    interpret (fun p => PMF.pure (f p)) (mdIter iv bs) = PMF.pure (mdEval f iv bs) := by
  induction bs generalizing iv with
  | nil => rfl
  | cons b bs ih =>
    simp only [mdIter, mdEval_cons, interpret_bind, interpret_query,
      PMF.monad_bind_eq_bind, PMF.pure_bind, ih]

/-! ### Plain Merkle–Damgård Length-Extension Attack -/

/-- Randomized length-extension distinguisher for unpadded Merkle–Damgård (`noncomputable`, with
no machine runtime bound — only query/cost bounds): samples `m₁ ← U_B` uniformly at random,
queries `h₁ ← H([m₁])`, `h₂ ← P(h₁, m₂)`, `h₂' ← H([m₁, m₂])`, and outputs `decide (h₂ = h₂')`.
Each fixed block equals the uniform sample `m₁` with probability `1 / |B|`. -/
@[expose] noncomputable def mdIndiffLenExtDistinguisher {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq H] (m₂ : B) :
    ProbOracleComp (IndiffSpec (List B) H (H × B) H) Bool := do
  let m₁ ← ProbOracleComp.sample (ProbComp.uniform B)
  let h₁ ← indiffQueryH [m₁]
  let h₂ ← indiffQueryP (h₁, m₂)
  let h₂' ← indiffQueryH [m₁, m₂]
  return decide (h₂ = h₂')

/-- `mdIndiffLenExtDistinguisher m₂` makes `3` external oracle calls (`2` to `H`, `1` to `P`). -/
theorem mdIndiffLenExtDistinguisher_isQueryBounded {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq H] (m₂ : B) :
    ProbOracleComp.IsQueryBounded (mdIndiffLenExtDistinguisher (H := H) m₂) 3 := by
  let spec := IndiffSpec (List B) H (H × B) H
  unfold mdIndiffLenExtDistinguisher indiffQueryH indiffQueryP
  refine .mono ?_ (by decide : 0 + (1 + (1 + (1 + 0))) ≤ 3)
  exact (ProbOracleComp.IsQueryBounded.sample (spec := spec) (ProbComp.uniform B)).bind
    fun m₁ =>
      (ProbOracleComp.IsQueryBounded.query (spec := spec) (.inl [m₁])).bind fun h₁ =>
        (ProbOracleComp.IsQueryBounded.query (spec := spec) (.inr (h₁, m₂))).bind fun h₂ =>
          (ProbOracleComp.IsQueryBounded.query (spec := spec) (.inl [m₁, m₂])).bind fun h₂' =>
            .pure (decide (h₂ = h₂')) 0

/-- Under block-length weighting (`H(ms) ↦ ms.length`, `P(h, b) ↦ 1`),
`mdIndiffLenExtDistinguisher m₂` has compression cost `4`. -/
theorem mdIndiffLenExtDistinguisher_costBounded {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq H] (m₂ : B) :
    IndiffDistinguisher.CostBounded (fun | .inl ms => ms.length | .inr _ => 1)
      (mdIndiffLenExtDistinguisher (H := H) m₂) 4 := by
  let spec := IndiffSpec (List B) H (H × B) H
  let cost : List B ⊕ H × B → ℕ := fun | .inl ms => ms.length | .inr _ => 1
  unfold mdIndiffLenExtDistinguisher indiffQueryH indiffQueryP IndiffDistinguisher.CostBounded
  refine .mono ?_ (by decide : 0 + (1 + (1 + (2 + 0))) ≤ 4)
  exact (ProbOracleComp.isCostBounded_sample (spec := spec) cost (ProbComp.uniform B)).bind
    fun m₁ =>
      (ProbOracleComp.isCostBounded_query (spec := spec) cost (.inl [m₁])).bind fun h₁ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) cost (.inr (h₁, m₂))).bind fun h₂ =>
          (ProbOracleComp.isCostBounded_query (spec := spec) cost (.inl [m₁, m₂])).bind
            fun h₂' => .pure (decide (h₂ = h₂')) 0

/-- In the real world `(mdIter iv, f)`, `mdIndiffLenExtDistinguisher` always outputs `true`. -/
theorem mdIndiffLenExt_real_eq_pure_true {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (iv : H) (m₂ : B) :
    indiffRealGame (mdIter iv) (indiffEagerUniformFunc (H × B) H)
      (mdIndiffLenExtDistinguisher m₂) = PMF.pure true := by
  rw [indiffEagerUniformFunc, indiffRealGame_eagerOracle]
  have hfixed (f : H × B → H) :
      indiffRealFixed (mdIter iv) f (mdIndiffLenExtDistinguisher m₂) = PMF.pure true := by
    unfold indiffRealFixed mdIndiffLenExtDistinguisher
    simp only [interpret_bind, ProbOracleComp.interpret_sample, indiffQueryH, indiffQueryP,
      ProbOracleComp.interpret_query, interpret_mdIter_pure,
      interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    rw [ProbComp.interpret_unifOracle, ProbComp.eval_uniform]
    have hall : (fun m₁ : B => PMF.pure (decide (f (mdEval f iv [m₁], m₂) =
        mdEval f iv [m₁, m₂]))) = fun _ => PMF.pure true := by
      funext m₁
      simp [mdEval]
    rw [hall]
    exact PMF.bind_const _ _
  simp [hfixed]

section PlainMDLowerBound

private structure LenExtState (H B : Type) where
  cache : RandomOracle.Cache (fun _ : List B => H)
  hit : Bool

private noncomputable def lenExtH1 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (h₁ : H) :
    (q : ℕ ⊕ List B) → StateT (LenExtState H B) PMF (probOracleSpec (fun _ : List B => H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr q => fun st =>
      if q = [m₁] then PMF.pure (h₁, ⟨st.cache, true⟩)
      else (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) q st.cache).map
        fun (y, c') => (y, ⟨c', st.hit || decide (q = [m₁, m₂])⟩)

private noncomputable def lenExtH2 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) :
    (q : ℕ ⊕ List B) → StateT (LenExtState H B) PMF (probOracleSpec (fun _ : List B => H) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr q => fun st =>
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) q st.cache).map
        fun (y, c') => (y, ⟨c', st.hit || decide (q = [m₁] ∨ q = [m₁, m₂])⟩)

private noncomputable def lenExtBaseHandler {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B] :
    (q : ℕ ⊕ List B) → StateT (RandomOracle.Cache (fun _ : List B => H)) PMF
      (probOracleSpec (fun _ : List B => H) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (RandomOracle.answer (fun _ => PMF.uniformOfFintype H))

private theorem lenExtH1_map_state {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (h₁ : H) (prog : ProbOracleComp (fun _ : List B => H) α) :
    ((interpret (lenExtH1 m₁ m₂ h₁) prog).run ⟨fun _ => none, false⟩).map
        (fun (a, st) => (a, Function.update st.cache [m₁] (some h₁))) =
      (interpret lenExtBaseHandler prog).run (Function.update (fun _ => none) [m₁] (some h₁)) := by
  refine run_interpret_map_state (lenExtH1 m₁ m₂ h₁) lenExtBaseHandler
    (fun st => Function.update st.cache [m₁] (some h₁)) (fun q st => ?_) prog _
  cases q with
  | inl n => simp [lenExtH1, lenExtBaseHandler, StateT.lift, PMF.map]
  | inr q =>
    by_cases hq : q = [m₁]
    · subst hq
      simp [lenExtH1, lenExtBaseHandler, RandomOracle.answer, PMF.pure_map]
    · simp only [lenExtH1, lenExtBaseHandler, hq, ↓reduceIte,
        RandomOracle.answer, Function.update_of_ne hq]
      cases hc : st.cache q with
      | none =>
        simp only [PMF.map_comp, Function.comp_def]
        congr 1 with y : 1
        exact Prod.ext rfl (Function.update_comm hq _ _ st.cache)
      | some y => simp [PMF.pure_map]

private theorem lenExt_identicalUntilBad {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (h₁ : H) :
    IdenticalUntilBad (lenExtH1 m₁ m₂ h₁) (lenExtH2 m₁ m₂) (fun st => st.hit = true) where
  agree := by
    rintro (n | q) ⟨c, hit⟩ hhit a ⟨c', hit'⟩ hhit'
    · rfl
    · obtain rfl : hit = false := Bool.eq_false_iff.mpr hhit
      obtain rfl : hit' = false := Bool.eq_false_iff.mpr hhit'
      by_cases h1 : q = [m₁]
      · simp [lenExtH1, lenExtH2, h1, PMF.map_apply]
      · by_cases h2 : q = [m₁, m₂]
        · simp [lenExtH1, lenExtH2, h2, PMF.map_apply]
        · simp [lenExtH1, lenExtH2, h1, h2]
  absorb_first := by
    rintro (n | q) ⟨c, _⟩ rfl x hp
    · supp_cases hp [lenExtH1, StateT.lift] with ⟨_, -, rfl⟩
      rfl
    · by_cases h1 : q = [m₁]
      · supp_cases hp [lenExtH1, h1]
        rfl
      · supp_cases hp [lenExtH1, h1] with ⟨_, -, rfl⟩
        rfl
  absorb_second := by
    rintro (n | q) ⟨c, _⟩ rfl x hp
    · supp_cases hp [lenExtH2, StateT.lift] with ⟨_, -, rfl⟩
      rfl
    · supp_cases hp [lenExtH2] with ⟨_, -, rfl⟩
      rfl

private theorem lenExtH2_none_of_good {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (prog : ProbOracleComp (fun _ : List B => H) α) {a : α}
    {c : RandomOracle.Cache (fun _ : List B => H)}
    (hmem : (a, ⟨c, false⟩) ∈
      ((interpret (lenExtH2 m₁ m₂) prog).run ⟨fun _ => none, false⟩).support) :
    c [m₁, m₂] = none := by
  have hinv := run_interpret_invariant (lenExtH2 m₁ m₂)
    (fun st => st.hit = false → st.cache [m₁, m₂] = none) ?_ prog ⟨fun _ => none, false⟩
    (fun _ => rfl) a ⟨c, false⟩ hmem
  · exact hinv rfl
  · rintro (n | q) st₀ h0 x st₁ hp h1
    · supp_cases hp [lenExtH2, StateT.lift] with ⟨_, -, rfl, rfl⟩
      exact h0 h1
    · supp_cases hp [lenExtH2] with ⟨⟨y, c'⟩, hy, rfl, rfl⟩
      dsimp only at h1 ⊢
      have hhit0 : st₀.hit = false := by
        simp only [Bool.or_eq_false_iff] at h1
        exact h1.1
      have hne : q ≠ [m₁, m₂] := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or] at h1
        exact h1.2.2
      cases hc₀ : st₀.cache q with
      | some v =>
        rw [RandomOracle.answer_of_some _ _ _ _ hc₀] at hy
        supp_cases hy
        exact h0 hhit0
      | none =>
        rw [RandomOracle.answer_of_none _ _ _ hc₀] at hy
        supp_cases hy with ⟨v, rfl⟩
        rw [Function.update_of_ne (Ne.symm hne)]
        exact h0 hhit0

private def lenExtTranscriptHit {H B : Type} [DecidableEq B] (m₁ m₂ : B)
    (tr : Transcript (probOracleSpec (fun _ : List B => H))) : Bool :=
  tr.any fun e => match e.1 with
    | .inl _ => false
    | .inr q => decide (q = [m₁] ∨ q = [m₁, m₂])

private theorem lenExt_withTranscript_eq_h2 {H B α : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (m₁ m₂ : B) (prog : ProbOracleComp (fun _ : List B => H) α) :
    ((interpret (withTranscript lenExtBaseHandler) prog).run (fun _ => none, [])).map
        (fun (a, st) => (a, ⟨st.1, lenExtTranscriptHit m₁ m₂ st.2⟩)) =
      (interpret (lenExtH2 m₁ m₂) prog).run ⟨fun _ => none, false⟩ := by
  refine run_interpret_map_state (withTranscript lenExtBaseHandler) (lenExtH2 m₁ m₂)
    (fun st => ⟨st.1, lenExtTranscriptHit m₁ m₂ st.2⟩) (fun q ⟨c, tr⟩ => ?_) prog _
  cases q with
  | inl n =>
    simp [withTranscript, lenExtBaseHandler, lenExtH2, StateT.lift, lenExtTranscriptHit, PMF.map]
  | inr q =>
    simp only [withTranscript, lenExtBaseHandler, lenExtH2, PMF.map_comp, Function.comp_def]
    congr 1 with ⟨y, c'⟩ : 1
    simp [lenExtTranscriptHit, Bool.or_comm]

private theorem lenExt_hit_prob_le {H B : Type} [Fintype B] [Nonempty B] [DecidableEq B]
    (m₂ : B) (qS : ℕ) (tr : Transcript (probOracleSpec (fun _ : List B => H)))
    (htr : (tr.map fun e => Sum.elim (fun _ => 0) (fun _ => 1) e.1).sum ≤ qS) :
    (PMF.uniformOfFintype B).toOuterMeasure {m₁ | lenExtTranscriptHit m₁ m₂ tr = true} ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  let extract : (q : ℕ ⊕ List B) × probOracleSpec (fun _ : List B => H) q → Option B :=
    fun e => match e.1 with
      | .inl _ => none
      | .inr [x] => some x
      | .inr [x, y] => if y = m₂ then some x else none
      | .inr _ => none
  let targets : List B := tr.filterMap extract
  have hsub : {m₁ : B | lenExtTranscriptHit m₁ m₂ tr = true} ⊆ {m₁ : B | m₁ ∈ targets} := by
    intro m₁ hm₁
    simp only [Set.mem_ofPred_eq, lenExtTranscriptHit, List.any_eq_true] at hm₁
    obtain ⟨e, he, hhit⟩ := hm₁
    refine List.mem_filterMap.mpr ⟨e, he, ?_⟩
    rcases e with ⟨n | q, r⟩
    · simp at hhit
    · simp only [decide_eq_true_eq] at hhit
      rcases hhit with rfl | rfl <;> simp [extract]
  have hlen : targets.length ≤
      (tr.map fun e => Sum.elim (fun _ => 0) (fun _ => 1) e.1).sum := by
    clear htr hsub
    dsimp only [targets]
    induction tr with
    | nil => simp
    | cons e rest ih =>
      rcases e with ⟨n | q, r⟩
      · simp [extract, ih]
      · simp only [List.filterMap_cons, List.map_cons, List.sum_cons, Sum.elim_inr]
        cases extract ⟨.inr q, r⟩ <;> simp <;> omega
  calc
    (PMF.uniformOfFintype B).toOuterMeasure {m₁ | lenExtTranscriptHit m₁ m₂ tr = true}
        ≤ (PMF.uniformOfFintype B).toOuterMeasure {m₁ | m₁ ∈ targets} :=
          MeasureTheory.measure_mono hsub
    _ ≤ (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card B) :=
          Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets
    _ ≤ (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
          rw [one_div]
          gcongr
          exact_mod_cast hlen.trans htr

private theorem lenExt_avg_bad_le {H B α : Type} [Fintype H] [Nonempty H]
    [Fintype B] [Nonempty B] [DecidableEq B] (m₂ : B) (qS : ℕ)
    (prog : ProbOracleComp (fun _ : List B => H) α)
    (hprog : ProbOracleComp.IsQueryBounded prog qS) :
    ((PMF.uniformOfFintype B).bind fun m₁ =>
      ((interpret (lenExtH2 m₁ m₂) prog).run ⟨fun _ => none, false⟩).map fun x => x.2.hit) true ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  let runT := (interpret (withTranscript lenExtBaseHandler) prog).run (fun _ => none, [])
  have hmap (m₁ : B) :
      ((interpret (lenExtH2 m₁ m₂) prog).run ⟨fun _ => none, false⟩).map (fun x => x.2.hit) =
        runT.map fun x => lenExtTranscriptHit m₁ m₂ x.2.2 := by
    rw [← lenExt_withTranscript_eq_h2 m₁ m₂ prog, PMF.map_comp]
    rfl
  simp_rw [hmap]
  rw [PMF.bind_apply]
  have hswap :
      (∑' m₁ : B, PMF.uniformOfFintype B m₁ *
          (runT.map fun x => lenExtTranscriptHit m₁ m₂ x.2.2) true) =
        ∑' x, runT x *
          (PMF.uniformOfFintype B).toOuterMeasure
            {m₁ | lenExtTranscriptHit m₁ m₂ x.2.2 = true} := by
    simp only [PMF.map_apply, PMF.toOuterMeasure_apply]
    conv_lhs =>
      arg 1
      ext m₁
      rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m₁ => ?_
    by_cases h : lenExtTranscriptHit m₁ m₂ x.2.2 = true <;> simp [h, mul_comm]
  rw [hswap]
  exact Probability.PMF.tsum_mul_le_of_support runT fun x hx =>
    lenExt_hit_prob_le m₂ qS x.2.2 (hprog.transcript_cost_le lenExtBaseHandler hx)

private theorem lenExt_inner_ideal_le {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [DecidableEq B] (S : IndiffSimulator (List B) H (H × B) H) (m₁ m₂ : B) (h₁ : H) :
    (((interpret lenExtBaseHandler (S.sim (h₁, m₂) S.init)).run
        (Function.update (fun _ => none) [m₁] (some h₁))).bind fun x =>
      ((RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂] x.2).map
        fun y => decide (x.1.1 = y.1))) true ≤
      (((interpret (lenExtH2 m₁ m₂) (S.sim (h₁, m₂) S.init)).run
          ⟨fun _ => none, false⟩).map fun x => x.2.hit) true +
        (Fintype.card H : ℝ≥0∞)⁻¹ := by
  let prog := S.sim (h₁, m₂) S.init
  let r1 := (interpret (lenExtH1 m₁ m₂ h₁) prog).run ⟨fun _ => none, false⟩
  let r2 := (interpret (lenExtH2 m₁ m₂) prog).run ⟨fun _ => none, false⟩
  let next : (H × S.State) × LenExtState H B → PMF Bool := fun x =>
    (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂]
      (Function.update x.2.cache [m₁] (some h₁))).map fun y => decide (x.1.1 = y.1)
  rw [← lenExtH1_map_state m₁ m₂ h₁ prog, PMF.bind_map]
  change (r1.bind next) true ≤ (r2.map fun x => x.2.hit) true + (Fintype.card H : ℝ≥0∞)⁻¹
  have hiub := lenExt_identicalUntilBad m₁ m₂ h₁
  rw [← PMF.toOuterMeasure_apply_singleton (r1.bind next) true]
  refine (Probability.PMF.toOuterMeasure_bind_le_add r1 next {x | x.2.hit = true} {true}
    (Fintype.card H : ℝ≥0∞)⁻¹ ?_).trans_eq ?_
  · rintro ⟨a, c, hit⟩ hmem hnot
    obtain rfl : hit = false := Bool.eq_false_iff.mpr hnot
    have hmem2 : (a, ⟨c, false⟩) ∈ r2.support := by
      rwa [PMF.mem_support_iff, ← hiub.run_apply prog _ a ⟨c, false⟩ hnot, ← PMF.mem_support_iff]
    have hupd : Function.update c [m₁] (some h₁) [m₁, m₂] = none := by
      rw [Function.update_of_ne (by simp), lenExtH2_none_of_good m₁ m₂ prog hmem2]
    dsimp only [next]
    rw [RandomOracle.answer_of_none _ _ _ hupd, PMF.map_comp, PMF.toOuterMeasure_map_apply]
    have hpre :
        ((fun y : H × RandomOracle.Cache (fun _ : List B => H) => decide (a.1 = y.1)) ∘
          fun v : H =>
            (v, Function.update (Function.update c [m₁] (some h₁)) [m₁, m₂] (some v))) ⁻¹'
          ({true} : Set Bool) = {a.1} := by
      ext v
      simp [eq_comm]
    rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  · rw [hiub.bad_eq, Probability.PMF.map_apply_eq_toOuterMeasure]

private theorem lenExt_ideal_eq {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B]
    (S : IndiffSimulator (List B) H (H × B) H) (m₂ : B) :
    indiffIdealGame (indiffLazyUniformRO (List B) H) S (mdIndiffLenExtDistinguisher m₂) =
      (PMF.uniformOfFintype B).bind fun m₁ =>
        (PMF.uniformOfFintype H).bind fun h₁ =>
          ((interpret lenExtBaseHandler (S.sim (h₁, m₂) S.init)).run
            (Function.update (fun _ => none) [m₁] (some h₁))).bind fun x =>
              (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) [m₁, m₂] x.2).map
                fun y => decide (x.1.1 = y.1) := by
  unfold indiffIdealGame mdIndiffLenExtDistinguisher
  dsimp only [indiffLazyUniformRO, indiffIdealHandler]
  rw [PMF.pure_bind]
  change ((interpret
    (sumHandler (m := StateT (RandomOracle.Cache (fun _ : List B => H) × S.State) PMF)
      (fun n => StateT.lift (ProbComp.unifOracle n))
      (sumHandler (fun x st => (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) x st.1).map
        fun (y, f') => (y, (f', st.2)))
        (fun p st => ((interpret lenExtBaseHandler (S.sim p st.2)).run st.1).map
          fun ((r, s'), f') => (r, (f', s'))))) _).run (fun _ => none, S.init)).map
            Prod.fst = _
  simp only [indiffQueryH, indiffQueryP, ProbOracleComp.query, run_interpret_bind,
    ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform, run_interpret_query,
    run_interpret_pure, sumHandler, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
  congr 1
  funext m₁
  rw [RandomOracle.answer_of_none (fun _ : List B => PMF.uniformOfFintype H)
    (fun _ => none) [m₁] rfl]
  simp only [PMF.bind_map, Function.comp_def, lenExtBaseHandler]
  rfl

private theorem lenExt_ideal_true_le {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (m₂ : B)
    (S : IndiffSimulator (List B) H (H × B) H) (qS : ℕ)
    (hS : ∀ h₁ : H, ProbOracleComp.IsQueryBounded (S.sim (h₁, m₂) S.init) qS) :
    indiffIdealGame (indiffLazyUniformRO (List B) H) S (mdIndiffLenExtDistinguisher m₂) true ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + (Fintype.card H : ℝ≥0∞)⁻¹ := by
  rw [lenExt_ideal_eq]
  refine le_trans (Probability.PMF.bind_apply_le_add_const_on_support _ true fun m₁ _ =>
    Probability.PMF.bind_apply_le_add_const_on_support _ true fun h₁ _ =>
      lenExt_inner_ideal_le S m₁ m₂ h₁) ?_
  refine add_le_add ?_ le_rfl
  rw [PMF.bind_comm]
  exact Probability.PMF.bind_apply_le_on_support _ fun h₁ _ =>
    lenExt_avg_bad_le m₂ qS _ (hS h₁)

/-- **Unregistered query-bounded step** (not the full cited endpoint separation; after
[CoronDodisMalinaudPuniya2005], tracking issue `#5293`): unconditional length-extension
distinguishing lower bound for unpadded block-level Merkle–Damgård (`mdIter`). Against
`mdIndiffLenExtDistinguisher m₂` (which is `noncomputable` and carries no machine runtime bound,
only query/cost bounds `IsQueryBounded 3` and block-cost `CostBounded _ 4`), every simulator `S`
making at most `qS` ideal queries on its initial call `(h₁, m₂)` from `S.init` has distinguishing
advantage at least `1 - qS / |B| - 1 / |H|`. This lower bound is positive exactly when
`qS / |B| + 1 / |H| < 1`. There is no computational runtime bound on `S`. -/
theorem le_indiffAdvantage_mdIter {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B] (iv : H) (m₂ : B)
    (S : IndiffSimulator (List B) H (H × B) H) (qS : ℕ)
    (hS : ∀ h₁ : H, ProbOracleComp.IsQueryBounded (S.sim (h₁, m₂) S.init) qS) :
    1 - (qS : ℝ) / Fintype.card B - 1 / Fintype.card H ≤
      indiffAdvantage (mdIter iv) (indiffEagerUniformFunc (H × B) H)
        (indiffLazyUniformRO (List B) H) S (mdIndiffLenExtDistinguisher m₂) := by
  rw [indiffAdvantage_eq, mdIndiffLenExt_real_eq_pure_true iv m₂]
  have hid : indiffIdealGame (indiffLazyUniformRO (List B) H) S
      (mdIndiffLenExtDistinguisher m₂) true ≤
      (qS : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + (Fintype.card H : ℝ≥0∞)⁻¹ :=
    lenExt_ideal_true_le m₂ S qS hS
  have hB : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at hid
  rw [← div_eq_mul_inv, ← one_div] at hid
  have hreal : (PMF.pure true true).toReal = 1 := by simp
  have habs := le_abs_self (1 - (indiffIdealGame (indiffLazyUniformRO (List B) H) S
    (mdIndiffLenExtDistinguisher m₂) true).toReal)
  rw [hreal]
  linarith

end PlainMDLowerBound

end Cslib.Crypto

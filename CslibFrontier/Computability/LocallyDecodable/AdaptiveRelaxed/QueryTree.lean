/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.QueryTree
public import CslibFrontier.Computability.LocallyDecodable.Basic
public import CslibFrontier.Init

import CslibFrontier.Probability.Product

/-!
# Bounded-depth adaptive query-tree compilation for relaxed local decoders

This module defines adaptive `(q, δ, ε_c, s)` relaxed local decoders over `ProbOracleComp`
(`RelaxedLocalDecoder`, `IsAdaptiveRelaxedTargetDecoder`, `IsAdaptiveRelaxedLDC`) allowing `⊥`
(`none`) aborts and repeated queries, and compiles every `q`-query-bounded probabilistic decoder
into a finite distribution over `Cslib.QueryTree` (`toQueryTreePMF`) preserving `decodeLaw`
(`map_eval_toQueryTreePMF`).

## Modeling conventions

* `Cslib.QueryTree P B α q` models deterministic adaptive query trees of depth at most `q`, where
  leaves `.ret out` permit early termination and `.query pos next` branches on the queried symbol
  `B` (repeated queries to `pos` along a branch are allowed).
* `IsAdaptiveRelaxedLDC` and `IsAdaptiveTreeLDC` adopt the **two-condition** relaxed local decoding
  formulation: completeness error at most `ε_c` (`≥ 1 - ε_c` outputting `some (x i)`) on
  uncorrupted codewords and relaxed soundness error at most `s` (`≤ s` outputting a non-abort
  symbol `some v` with `v ≠ x i`) on every word within Hamming radius `δ |P|`, omitting any
  separate average non-abort (`≠ ⊥`) rate condition. Lower bounds proved from `IsAdaptiveRelaxedLDC`
  or `IsAdaptiveTreeLDC` therefore apply strictly more generally than under the three-condition
  definition.

## Main definitions

* `Cslib.Code.RelaxedLocalDecoder`, `Cslib.Code.IsAdaptiveRelaxedTargetDecoder`,
  `Cslib.Code.IsAdaptiveRelaxedLDC`, `Cslib.Code.IsAdaptiveTreeTargetDecoder`,
  `Cslib.Code.IsAdaptiveTreeLDC`.
* `Cslib.Code.toQueryTreePMF`: presampled tree distribution matching `decodeLaw`.

## Main results

* `Cslib.Code.map_eval_toQueryTreePMF`:
  `(toQueryTreePMF q prog hq).map (·.eval y) = decodeLaw prog y`.
* `Cslib.Code.IsAdaptiveRelaxedTargetDecoder.toTreeTargetDecoder`,
  `Cslib.Code.IsAdaptiveRelaxedLDC.toAdaptiveTreeLDC`: embedding `ProbOracleComp` relaxed decoders
  into bounded-depth adaptive query-tree distributions.
-/

public section

namespace Cslib.Code

open Finset OracleComp
open Cslib.Probability.PMF

/-! ### Adaptive relaxed decoders and tree compilation -/

section Decoders

variable {ι P B A : Type}

/-- An adaptive relaxed local decoder: for each message index `i`, a probabilistic oracle program
querying codeword coordinates `P → B` and outputting `Option A` (`none` = abort `⊥`). -/
abbrev RelaxedLocalDecoder (ι P B A : Type) :=
  ι → ProbOracleComp (fun _ : P => B) (Option A)

/-- Adaptive `(q, δ, ε_c, s)` relaxed target decoder over `ProbOracleComp`. -/
structure IsAdaptiveRelaxedTargetDecoder [Fintype P] [DecidableEq B] [DecidableEq A]
    {X : Type} (C : X → P → B) (target : X → ι → A) (q : ℕ) (δ ε_c s : ℝ)
    (D : RelaxedLocalDecoder ι P B A) : Prop where
  /-- Every target decoder makes at most `q` queries on every execution path. -/
  isQueryBounded : ∀ i, (D i).IsQueryBounded q
  /-- Completeness `≥ 1 - ε_c` on every uncorrupted codeword. -/
  completeness : ∀ x i, 1 - ε_c ≤ (decodeLaw (D i) (C x) (some (target x i))).toReal
  /-- Relaxed soundness `≤ s` against outputting a wrong non-abort symbol. -/
  soundness : ∀ x i (w : P → B), (hammingDist w (C x) : ℝ) ≤ δ * Fintype.card P →
    ((decodeLaw (D i) w).toOuterMeasure
      {o : Option A | o ≠ some (target x i) ∧ o ≠ none}).toReal ≤ s

/-- Existence of an adaptive `(q, δ, ε_c, s)` relaxed local decoder for `C`. -/
@[expose] def IsAdaptiveRelaxedLDC [Fintype P] [DecidableEq B] [DecidableEq A]
    (C : (ι → A) → P → B) (q : ℕ) (δ ε_c s : ℝ) : Prop :=
  ∃ D : RelaxedLocalDecoder ι P B A,
    IsAdaptiveRelaxedTargetDecoder C (fun x i => x i) q δ ε_c s D

/-- Tree-distribution form of an adaptive `(q, δ, ε_c, s)` relaxed target decoder. -/
structure IsAdaptiveTreeTargetDecoder [Fintype P] [DecidableEq B] [DecidableEq A]
    {X : Type} (C : X → P → B) (target : X → ι → A) {q : ℕ} (δ ε_c s : ℝ)
    (μ : ι → PMF (QueryTree P B (Option A) q)) : Prop where
  /-- Completeness `≥ 1 - ε_c` on every uncorrupted codeword. -/
  completeness : ∀ x i,
    1 - ε_c ≤ (((μ i).map (·.eval (C x))) (some (target x i))).toReal
  /-- Relaxed soundness `≤ s` against outputting a wrong non-abort symbol. -/
  soundness : ∀ x i (w : P → B), (hammingDist w (C x) : ℝ) ≤ δ * Fintype.card P →
    (((μ i).map (·.eval w)).toOuterMeasure
      {o : Option A | o ≠ some (target x i) ∧ o ≠ none}).toReal ≤ s

/-- Existence of a `q`-bounded adaptive query-tree `(δ, ε_c, s)` relaxed local decoder for `C`. -/
@[expose] def IsAdaptiveTreeLDC [Fintype P] [DecidableEq B] [DecidableEq A]
    (C : (ι → A) → P → B) (q : ℕ) (δ ε_c s : ℝ) : Prop :=
  ∃ μ : ι → PMF (QueryTree P B (Option A) q),
    IsAdaptiveTreeTargetDecoder C (fun x i => x i) δ ε_c s μ

/-- Presample all internal coins of a `q`-query-bounded `ProbOracleComp` into a distribution over
`QueryTree P B α q`. -/
noncomputable def toQueryTreePMF {P B α : Type} [Finite P] [Fintype B] [Finite α] :
    (q : ℕ) → (prog : ProbOracleComp (fun _ : P => B) α) → prog.IsQueryBounded q →
      PMF (QueryTree P B α q)
  | _, .pure a, _ => PMF.pure (.ret a)
  | q, .liftBind (.inl n) cont, h =>
    (ProbComp.unifOracle n).bind fun c =>
      toQueryTreePMF q (cont c) ((IsCostBounded.liftBind_iff.mp h).2 c)
  | 0, .liftBind (.inr _) _, h =>
    False.elim (by have := (IsCostBounded.liftBind_iff.mp h).1; simp at this)
  | q + 1, .liftBind (.inr j) cont, h =>
    (Cslib.Probability.PMF.pi fun b : B => toQueryTreePMF q (cont b) (by
      have h2 := (IsCostBounded.liftBind_iff.mp h).2 b
      simpa using h2)).map (.query j)

/-- Evaluating the compiled query-tree distribution on `y` reproduces `decodeLaw prog y`. -/
theorem map_eval_toQueryTreePMF {P B α : Type} [Finite P] [Fintype B] [Finite α] (q : ℕ)
    (prog : ProbOracleComp (fun _ : P => B) α) (hq : prog.IsQueryBounded q) (y : P → B) :
    (toQueryTreePMF q prog hq).map (·.eval y) = decodeLaw prog y := by
  induction prog generalizing q with
  | pure a =>
    change (PMF.pure (QueryTree.ret a : QueryTree P B α q)).map (·.eval y) = decodeLaw (pure a) y
    rw [PMF.pure_map, decodeLaw_pure]
    rfl
  | liftBind q' cont ih =>
    cases q' with
    | inl n =>
      change ((ProbComp.unifOracle n).bind fun c =>
          toQueryTreePMF q (cont c) _).map (·.eval y) =
        decodeLaw (OracleComp.query (.inl n) >>= cont) y
      rw [PMF.map_bind, decodeLaw_bind, decodeLaw_query_inl]
      exact congrArg _ (funext fun c => ih c q _)
    | inr j =>
      cases q with
      | zero => exact False.elim (by have := (IsCostBounded.liftBind_iff.mp hq).1; simp at this)
      | succ q' =>
        change ((Cslib.Probability.PMF.pi fun b : B => toQueryTreePMF q' (cont b) _).map
            (QueryTree.query j)).map (·.eval y) =
          decodeLaw (OracleComp.query (.inr j) >>= cont) y
        rw [PMF.map_comp]
        have hcomp : ((fun t : QueryTree P B α (q' + 1) => t.eval y) ∘
            QueryTree.query j) =
            (fun next : B → QueryTree P B α q' => (next (y j)).eval y) := rfl
        rw [hcomp,
          show (fun next : B → QueryTree P B α q' => (next (y j)).eval y) =
            (fun t : QueryTree P B α q' => t.eval y) ∘ (fun next => next (y j)) from rfl,
          ← PMF.map_comp, pi_map_eval, decodeLaw_bind, decodeLaw_query_inr, PMF.pure_bind]
        exact ih (y j) q' _

/-- Any `IsAdaptiveRelaxedTargetDecoder` induces an `IsAdaptiveTreeTargetDecoder`. -/
theorem IsAdaptiveRelaxedTargetDecoder.toTreeTargetDecoder [Fintype P] [Fintype B]
    [DecidableEq B] [Finite A] [DecidableEq A] {X : Type} {C : X → P → B} {target : X → ι → A}
    {q : ℕ} {δ ε_c s : ℝ} {D : RelaxedLocalDecoder ι P B A}
    (hD : IsAdaptiveRelaxedTargetDecoder C target q δ ε_c s D) :
    IsAdaptiveTreeTargetDecoder C target δ ε_c s
      (fun i => toQueryTreePMF q (D i) (hD.isQueryBounded i)) where
  completeness x i := by
    rw [map_eval_toQueryTreePMF]
    exact hD.completeness x i
  soundness x i w hw := by
    rw [map_eval_toQueryTreePMF]
    exact hD.soundness x i w hw

/-- Every `IsAdaptiveRelaxedLDC` embeds as an `IsAdaptiveTreeLDC` with identical parameters. -/
theorem IsAdaptiveRelaxedLDC.toAdaptiveTreeLDC [Fintype P] [Finite B]
    [DecidableEq B] [Finite A] [DecidableEq A] {C : (ι → A) → P → B} {q : ℕ} {δ ε_c s : ℝ}
    (hC : IsAdaptiveRelaxedLDC C q δ ε_c s) :
    IsAdaptiveTreeLDC C q δ ε_c s := by
  let := Fintype.ofFinite B
  exact let ⟨_, hD⟩ := hC; ⟨_, hD.toTreeTargetDecoder⟩

end Decoders

end Cslib.Code

/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankWalk
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankPrefix
public import CslibFrontier.Computability.LogSpaceDerandomization.FourthRootHierarchyParams

/-!
# Full rank environments for finite hierarchy prefixes

This module re-exports the H4 rate grid (`HierarchyRankGrid`), conditional component walks
(`HierarchyRankWalk`), and dense/hierarchy prefix laws (`HierarchyRankPrefix`), and defines
the incoming-gated request evaluators (`rawNormalized`, `correctionRequest`,
`rawIncomingNormalized`) together with their range, zero-extension, rank-dependency, and
conditional-walk contraction results.

`rawIncomingNormalized_noise` applies the component-walk fourth-moment theorem to the actual
signed raw residual with incoming-gated normalized correction children. Its right-hand side
retains the raw input fourth moment. It does not prove incoming `I` / `h` / `τ` margins,
true-mean or reward approximation, statistical induction, a native implementation, or a class
equality.

## Main definitions

* `rawNormalized`: signed raw residual sample with normalized dense children.
* `correctionRequest`: actual incoming-gated main correction normalization on `Environment P J`.
* `rawIncomingNormalized`: actual incoming-normalized signed residual sample.

## Main results

* `normalizedRequest_mem_Icc_of_gate`, `normalizedRequest_zero_off_usage`: uniform range and
  usage zero extension of `normalizedRequest`.
* `correctionRequest_eq_zero_of_not_usage`: usage zero extension of `correctionRequest`.
* `rawNormalized_noise`, `rawIncomingNormalized_noise`: contraction from raw input fourth moments.
-/

public section
namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix
open Finset Cslib Cslib.Probability RotationMap Matrix Cslib.LogSpaceDerandomization
  Cslib.LogSpaceDerandomization.HierarchyParams
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]
variable {V : Type*}

/-- Uniform range bound for `normalizedRequest` with any bounded cutoff and `[0, 1]`-valued gate.
The clipped denominator at most doubles the cutoff bound. -/
theorem normalizedRequest_mem_Icc_of_gate [Fintype V] {k : ℕ}
    (D : ZMod P) (ident : V → ZMod P)
    (r : HierarchyTask.Request k (Fin J) (ZMod P)) (cutoff gate : ℝ → ℝ) (K : ℕ)
    {CB : ℝ} (hCB : 0 ≤ CB) (hcut : ∀ d, cutoff d ∈ Set.Icc 0 CB)
    (hgate : ∀ v, gate v ∈ Set.Icc 0 1)
    (raw prep : Environment P J → Matrix V V ℝ)
    (σ : Environment P J) (x y : V) :
    normalizedRequest D ident r cutoff gate K raw prep σ x y ∈ Set.Icc 0 (2 * CB) := by
  unfold normalizedRequest
  split_ifs
  · exact DenseRowRecipe.normalized_mem_Icc _ _ _ _ _ _ _ hCB hcut hgate _ _ _ _ _
  · exact ⟨le_rfl, by positivity⟩

/-- A normalized request is zero off its own usage channel. Source membership is not
claimed: arbitrary completed inputs may give nonzero values outside the source domain. -/
theorem normalizedRequest_zero_off_usage [Fintype V] {q : ℕ}
    (D : ZMod P) (ident : V → ZMod P)
    (r : HierarchyTask.Request q (Fin J) (ZMod P)) (cutoff gate : ℝ → ℝ) (K : ℕ)
    (raw prep : Environment P J → Matrix V V ℝ) (σ : Environment P J) (x y : V)
    (hy : ¬ r.usage.retains (channels D) σ (ident y)) :
    normalizedRequest D ident r cutoff gate K raw prep σ x y = 0 := by
  unfold normalizedRequest
  split_ifs with hr
  · have ht : ¬ coordinate D r.usage (σ r.terminal.role) (ident y) := by
      simpa only [coordinate, CorrectionRowTask.Channel.retains, channels, hr.2.1] using hy
    simp only [DenseRowRecipe.normalized, Equiv.piSplitAt_apply, ht, ↓reduceIte]
  · rfl

/-- One real signed raw residual sample, whose four children use the actual
normalized recipe, its original raw ranks and clipped preparatory denominator. -/
@[expose] noncomputable def rawNormalized [Fintype V] {k : ℕ} (D : ZMod P) (ident : V → ZMod P)
    (R : RoleProfile J)
    (l bin ks km kt kb : ℕ) (ss sm st : List (ZMod P))
    (cutoff gate : ℝ → ℝ) (K : ℕ)
    (raw : HierarchyTask.Request k (Fin J) (ZMod P) →
      Environment P J → Matrix V V ℝ)
    (prep : HierarchyTask.Request k (Fin J) (ZMod P) →
      Environment P J → Matrix V V ℝ)
    (σ : Environment P J) : Matrix V V ℝ :=
  HierarchyTask.rawSample (fun role b suffix σ v => channels D role b suffix σ (ident v))
    l bin .residual
    (gridChannel R.source ks ss) (gridChannel R.midpoint km sm)
    (gridChannel R.terminal kt st) (rate kb)
    (fun r => normalizedRequest D ident r cutoff gate K (raw r) (prep r) σ)

/-- Full integrated contraction for the actual normalized-child raw sample.
There is one prime, one fixed role product, and torus `M = 1`. No desired noise or
conditional-moment hypothesis is supplied by the client. -/
theorem rawNormalized_noise [Fintype V] {k : ℕ} (D : ZMod P) (ident : V → ZMod P)
    (R : RoleProfile J)
    (l bin ks km kt kb : ℕ) (ss sm st : List (ZMod P))
    (cutoff gate : ℝ → ℝ) (K : ℕ)
    (raw : HierarchyTask.Request k (Fin J) (ZMod P) →
      Environment P J → Matrix V V ℝ)
    (prep : HierarchyTask.Request k (Fin J) (ZMod P) →
      Environment P J → Matrix V V ℝ)
    {N u : ℝ} (hNu : 0 ≤ N * u) (steps : ℕ) :
    let a := fun v => CopyPadding.identifier D ss (ident v)
    let b := fun v => CopyPadding.identifier D st (ident v)
    let F := rawNormalized D ident R l bin ks km kt kb ss sm st cutoff gate K raw prep
    let G := graph R.source R.terminal R.source_terminal (side P ks) (side P kt)
      (side_le P ks) (side_le P kt) a b
    rowNormPow 4 N u (X R.source (side P ks) a) (Y R.terminal (side P kt) b)
      (fun σ x z => conditionalWalk (X R.source (side P ks) a)
        (Y R.terminal (side P kt) b) G (fun _ _ => steps) F σ x z -
        rowSliceMean (X R.source (side P ks) a) (Y R.terminal (side P kt) b) F x z) ≤
      32 * walkContraction J ^ (2 * steps) *
        rowNormPow 4 N u (X R.source (side P ks) a) (Y R.terminal (side P kt) b) F :=
  noise R.source R.terminal R.source_terminal _ _ (side_le P ks) (side_le P kt) _ _ hNu steps _

/-- Equal rank environments give identical actual raw / normalized samples,
regardless of any external deterministic record. No random salt coordinate is
present in either sample or conditional averaging space. This concerns this
client; the eventual recursive estimator must prove the analogous factorization. -/
theorem rawNormalized_rank_dependency [Fintype V] {k : ℕ} {Input : Type*}
    (ranks : Input → Environment P J) (D : ZMod P) (ident : V → ZMod P)
    (R : RoleProfile J)
    (l bin ks km kt kb : ℕ) (ss sm st : List (ZMod P))
    (raw : HierarchyTask.Request k (Fin J) (ZMod P) →
      Environment P J → Matrix V V ℝ)
    (prep : HierarchyTask.Request k (Fin J) (ZMod P) →
      Environment P J → Matrix V V ℝ)
    {a b : Input} (hab : ∀ j, ranks a j = ranks b j) :
    rawNormalized D ident R l bin ks km kt kb ss sm st cutoff gate 66 raw prep (ranks a) =
      rawNormalized D ident R l bin ks km kt kb ss sm st cutoff gate 66 raw prep (ranks b) :=
  congrArg _ (funext hab)

/-- Actual incoming-gated main correction normalization on the entire rank
environment, with raw row / incoming ranks and the inherited source / usage mean.
This evaluates the recipe; it does not assert its later incoming-margin laws. -/
@[expose] noncomputable def correctionRequest [Fintype V] {k : ℕ}
    (D : ZMod P) (ident : V → ZMod P)
    (r : HierarchyTask.Request k (Fin J) (ZMod P))
    (I : ℝ → ℝ → ℝ) (τ ρ Q γ : ℝ → ℝ) (K Kc : ℕ)
    (raw prep : Environment P J → Matrix V V ℝ)
    (maximum : Environment P J → V → ℝ) (σ : Environment P J) (x y : V) : ℝ :=
  if h : Admissible r then
    let split := Equiv.piSplitAt r.terminal.role (fun _ : Fin J => FrameChannel P 4 1)
    CorrectionRowRecipe.normalized I τ ρ Q γ K Kc r.terminal.rate
      (fun rest x => coordinate D r.source (rest ⟨r.source.role, h.1⟩) (ident x))
      (fun A v => coordinate D r.terminal A (ident v))
      (fun A v => coordinate D r.usage A (ident v)) (raw σ)
      (fun p => prep (split.symm (p.2, p.1))) (maximum σ)
      ((split σ).2, (split σ).1) x y
  else 0

/-- Zero extension on the actual usage channel, without a child-moment premise. -/
theorem correctionRequest_eq_zero_of_not_usage [Fintype V] {k : ℕ}
    (D : ZMod P) (ident : V → ZMod P)
    (r : HierarchyTask.Request k (Fin J) (ZMod P))
    (I : ℝ → ℝ → ℝ) (τ ρ Q γ : ℝ → ℝ) (K Kc : ℕ)
    (raw prep : Environment P J → Matrix V V ℝ) (maximum : Environment P J → V → ℝ)
    (σ : Environment P J) (x y : V)
    (hy : ¬ r.usage.retains (channels D) σ (ident y)) :
    correctionRequest D ident r I τ ρ Q γ K Kc raw prep maximum σ x y = 0 := by
  unfold correctionRequest
  split_ifs with hr
  · have ht : ¬ coordinate D r.usage (σ r.terminal.role) (ident y) := by
      simpa only [coordinate, CorrectionRowTask.Channel.retains, channels, hr.2.1] using hy
    simp only [Equiv.piSplitAt_apply, CorrectionRowRecipe.normalized, ht, ↓reduceIte]
  · rfl

/-- Actual residual calls use dense base bins, incoming-gated main correction
children, and a literal zero at correction iteration zero. No callback supplies
the environment model, slice representation, walk identity or noise bound. -/
@[expose] noncomputable def rawIncomingNormalized [Fintype V] {k : ℕ}
    (HP : FourthRootHierarchyParams 16 1 16 32 8)
    (D : ZMod P) (ident : V → ZMod P)
    (R : RoleProfile J)
    (l bin ks km kt kb : ℕ) (ss sm st : List (ZMod P))
    (I : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (Kc : ℕ) (binCutoff : ℝ → ℝ)
    (raw prep : HierarchyTask.Request k (Fin J) (ZMod P) →
      Environment P J → Matrix V V ℝ)
    (maximum : HierarchyTask.Request k (Fin J) (ZMod P) → Environment P J → V → ℝ)
    (σ : Environment P J) : Matrix V V ℝ :=
  HierarchyTask.rawSample (fun role b suffix σ v => channels D role b suffix σ (ident v))
    l bin .residual (gridChannel R.source ks ss) (gridChannel R.midpoint km sm)
    (gridChannel R.terminal kt st) (rate kb) (fun r =>
      match r.task with
      | .row _ (.correction _) => 0
      | .row _ (.normalized _) => correctionRequest D ident r I τ HP.ρ
          HP.toHierarchyParams.atomCutoff HP.γ HP.K Kc (raw r) (prep r) (maximum r) σ
      | _ => normalizedRequest D ident r binCutoff HP.ρ HP.K (raw r) (prep r) σ)

/-- Integrated contraction for actual raw residual requests with incoming-gated
normalized main children, including source-released product-right and negative
correction. Every earlier raw / preparatory / pilot child may depend on all rank roles.
The bound retains the raw input fourth moment, not an assumed output certificate. -/
theorem rawIncomingNormalized_noise [Fintype V] {k : ℕ}
    (HP : FourthRootHierarchyParams 16 1 16 32 8)
    (D : ZMod P) (ident : V → ZMod P)
    (R : RoleProfile J)
    (l bin ks km kt kb : ℕ) (ss sm st : List (ZMod P))
    (I : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (Kc : ℕ) (binCutoff : ℝ → ℝ)
    (raw prep : HierarchyTask.Request k (Fin J) (ZMod P) →
      Environment P J → Matrix V V ℝ)
    (maximum : HierarchyTask.Request k (Fin J) (ZMod P) → Environment P J → V → ℝ)
    {N u : ℝ} (hNu : 0 ≤ N * u) (steps : ℕ) :
    let a := fun v => CopyPadding.identifier D ss (ident v)
    let b := fun v => CopyPadding.identifier D st (ident v)
    let F := rawIncomingNormalized HP D ident R l bin ks km kt kb ss sm st
      I τ Kc binCutoff raw prep maximum
    let G := graph R.source R.terminal R.source_terminal (side P ks) (side P kt)
      (side_le P ks) (side_le P kt) a b
    rowNormPow 4 N u (X R.source (side P ks) a) (Y R.terminal (side P kt) b)
      (fun σ x z => conditionalWalk (X R.source (side P ks) a)
        (Y R.terminal (side P kt) b) G (fun _ _ => steps) F σ x z -
        rowSliceMean (X R.source (side P ks) a) (Y R.terminal (side P kt) b) F x z) ≤
      32 * walkContraction J ^ (2 * steps) *
        rowNormPow 4 N u (X R.source (side P ks) a) (Y R.terminal (side P kt) b) F :=
  noise R.source R.terminal R.source_terminal _ _ (side_le P ks) (side_le P kt) _ _ hNu steps _

/-- Exact-route dependence for the incoming-gated client itself. -/
theorem rawIncomingNormalized_rank_dependency [Fintype V] {k : ℕ} {Input : Type*}
    (ranks : Input → Environment P J) (HP : FourthRootHierarchyParams 16 1 16 32 8)
    (D : ZMod P) (ident : V → ZMod P)
    (R : RoleProfile J)
    (l bin ks km kt kb : ℕ) (ss sm st : List (ZMod P))
    (I : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (Kc : ℕ) (binCutoff : ℝ → ℝ)
    (raw prep : HierarchyTask.Request k (Fin J) (ZMod P) →
      Environment P J → Matrix V V ℝ)
    (maximum : HierarchyTask.Request k (Fin J) (ZMod P) → Environment P J → V → ℝ)
    {a b : Input} (hab : ∀ j, ranks a j = ranks b j) :
    rawIncomingNormalized HP D ident R l bin ks km kt kb ss sm st
      I τ Kc binCutoff raw prep maximum (ranks a) =
    rawIncomingNormalized HP D ident R l bin ks km kt kb ss sm st
      I τ Kc binCutoff raw prep maximum (ranks b) :=
  congrArg _ (funext hab)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

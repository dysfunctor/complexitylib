/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankGrid
public import CslibFrontier.Computability.LogSpaceDerandomization.PairwiseIndependentHash.RowFourthMoment
public import CslibFrontier.Foundations.Probability.SpectralPayment

/-!
# Conditional component walks on H4 rank environments

The retained-pair slice of `Environment P J` splits into independent frame coordinates via
`pairEquiv`, where unconditioned spectator roles remain full side-`P` slices. Transporting the
lazy component move yields `graph`, whose exact one-step walk identity is `graph_walk` and whose
fourth-moment contraction is `noise` with factor `walkContraction J`.

This module also provides `walkContraction_pos` and `walkContraction_payment` so downstream
walk-allocation theorems share one spectral payment proof instead of repeating the `155648`
denominator algebra, together with the single-environment `normalizedRequest` and its
`normalizer_full` / `normalizedRequest_formula` identities.

## Main definitions

* `pairEquiv`: all-coordinate representation of a retained pair.
* `graph`: the transported lazy component walk, with `M = 1`.
* `walkContraction`: contraction factor of the component walks on `Environment P J`.
* `normalizedRequest`: `DenseRowRecipe.normalized` on the full single-environment terminal split.

## Main results

* `rowNormPow_congr_masks`: integrated row-norm congruence under logically equivalent masks.
* `graph_walk`: exact transported one-step operator identity.
* `noise`, `walkContraction_payment`: fourth-moment contraction and spectral walk-length payment.
* `normalizer_full`, `normalizedRequest_formula`: full-environment normalizer and formula.
-/

public section
namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix
open Finset Cslib Cslib.Probability RotationMap Matrix Cslib.LogSpaceDerandomization
  Cslib.LogSpaceDerandomization.HierarchyParams
open scoped BigOperators

/-- Congruence of `Cslib.rowNormPow` under logically equivalent source and terminal masks,
independent of their `Decidable` instances. -/
theorem rowNormPow_congr_masks {Ω V : Type*} [Fintype Ω] [Fintype V]
    {p : ℕ} {N u : ℝ} {X₁ X₂ Y₁ Y₂ : Ω → V → Prop}
    [∀ σ x, Decidable (X₁ σ x)] [∀ σ x, Decidable (X₂ σ x)]
    [∀ σ y, Decidable (Y₁ σ y)] [∀ σ y, Decidable (Y₂ σ y)]
    (hX : ∀ σ x, X₁ σ x ↔ X₂ σ x) (hY : ∀ σ y, Y₁ σ y ↔ Y₂ σ y)
    (Z : Ω → V → V → ℝ) :
    rowNormPow p N u X₁ Y₁ Z = rowNormPow p N u X₂ Y₂ Z := by
  unfold rowNormPow
  congr 1
  refine expect_congr rfl fun σ _ => sum_congr (by ext x; simp [hX]) fun x _ =>
    sum_congr (by ext y; simp [hY]) fun _ _ => rfl

variable {P J : ℕ} [Fact P.Prime]
variable {V : Type*}

/-- Exact full-coordinate equivalence. No role is omitted or averaged externally. -/
@[expose] noncomputable def pairEquiv (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ)
    (a b : V → ZMod P) (x z : V) :
    RetainedPairSlice (X s Ls a) (Y t Lt b) x z ≃
      ((∀ j, RetentionSlice P 4 1 (pairSide (P := P) s t Ls Lt j) (pairId s t (a x) (b z) j)) ×
        (Fin 4 → ZMod 1)) where
  toFun σ := (fun j => ⟨σ.val j, by
    have hs := (mem_filter.1 σ.property).2.1
    have ht := (mem_filter.1 σ.property).2.2
    by_cases hj : j = s
    · subst j
      simpa [pairSide, pairId, X] using hs
    · by_cases hjt : j = t
      · subst j
        simpa [pairSide, pairId, hst.symm, Y] using ht
      · simpa [pairSide, pairId, hj, hjt] using full_retains (σ.val j) 0⟩, 0)
  invFun u := ⟨fun j => (u.1 j).val, by
    apply mem_filter.2
    refine ⟨mem_univ _, ?_, ?_⟩
    · simpa [X, pairSide, pairId] using (u.1 s).property
    · simpa [Y, pairSide, pairId, hst.symm] using (u.1 t).property⟩
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

/-- All full-environment coordinates are recovered pointwise, including the
unconditioned roles represented as public-id full slices. -/
theorem pairEquiv_coordinate (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ)
    (a b : V → ZMod P) (x z : V)
    (σ : RetainedPairSlice (X s Ls a) (Y t Lt b) x z) (j : Fin J) :
    ((pairEquiv s t hst Ls Lt a b x z σ).1 j).val = σ.val j := rfl

/-- Actual graph on retained environments: one independent rank coordinate moves;
the exact-route `M = 1` coordinate is the unique point. -/
@[expose] noncomputable def graph (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ)
    [NeZero Ls] [NeZero Lt] (hs : Ls ≤ P) (ht : Lt ≤ P)
    (a b : V → ZMod P) (x z : V) :=
  (((ofPerms (componentMove 4 1 (fun _ : Fin J => P) (pairSide (P := P) s t Ls Lt))).lazy.reindex
    (componentEquiv 1 (pairSide_le s t Ls Lt hs ht) (pairId s t (a x) (b z))).symm).reindex
      (pairEquiv s t hst Ls Lt a b x z).symm)

/-- Explicit one-step operator identity for the graph actually used by noise:
transport an ordinary lazy component move, then recover every rank role. -/
theorem graph_walk (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ)
    [NeZero Ls] [NeZero Lt] (hs : Ls ≤ P) (ht : Lt ≤ P)
    (a b : V → ZMod P) (x z : V)
    (f : RetainedPairSlice (X s Ls a) (Y t Lt b) x z → ℝ)
    (σ : RetainedPairSlice (X s Ls a) (Y t Lt b) x z) :
    (graph s t hst Ls Lt hs ht a b x z).walk f σ =
      (ofPerms (componentMove 4 1 (fun _ : Fin J => P) (pairSide (P := P) s t Ls Lt))).lazy.walk
        (fun c => f ((pairEquiv s t hst Ls Lt a b x z).symm
          ((componentEquiv 1 (pairSide_le s t Ls Lt hs ht) (pairId s t (a x) (b z))).symm c)))
        (componentEquiv 1 (pairSide_le s t Ls Lt hs ht) (pairId s t (a x) (b z))
          (pairEquiv s t hst Ls Lt a b x z σ)) := rfl

/-- The contraction factor of the component walks on `Environment P J`. -/
noncomputable abbrev walkContraction (J : ℕ) : ℝ := 1 - 1 / (155648 * (J + 1) * (4 : ℝ) ^ 4)

/-- The component-walk contraction factor is strictly positive for every role count `J`. -/
theorem walkContraction_pos (J : ℕ) : 0 < walkContraction J := by
  have hden : (1 : ℝ) < 155648 * (J + 1) * (4 : ℝ) ^ 4 := by
    linarith [Nat.cast_nonneg (α := ℝ) J]
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hden)

/-- Spectral walk-length payment specialized to the H4 component-walk contraction factor. -/
theorem walkContraction_payment (J : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (slack steps : ℕ) (hsteps : spectralWalkLength (walkContraction J) C ε slack ≤ steps) :
    C * walkContraction J ^ (2 * steps) ≤ (ε * (64 : ℝ)⁻¹ ^ slack) ^ 4 :=
  spectralWalkLength_payment (walkContraction_pos J) (sub_lt_self _ (by positivity))
    hC hε slack steps hsteps

/-- The full retained-pair / operator obligations are discharged for this concrete
rank environment, uniformly in the one supplied prime and both natural sides. -/
theorem noise [Fintype V] (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ)
    [NeZero Ls] [NeZero Lt] (hs : Ls ≤ P) (ht : Lt ≤ P)
    (a b : V → ZMod P) {N u : ℝ} (hNu : 0 ≤ N * u)
    (steps : ℕ) (F : Environment P J → V → V → ℝ) :
    rowNormPow 4 N u (X s Ls a) (Y t Lt b) (fun σ x z =>
      conditionalWalk (X s Ls a) (Y t Lt b) (graph s t hst Ls Lt hs ht a b)
        (fun _ _ => steps) F σ x z - rowSliceMean (X s Ls a) (Y t Lt b) F x z) ≤
    32 * walkContraction J ^ (2 * steps) *
      rowNormPow 4 N u (X s Ls a) (Y t Lt b) F := by
  apply rowNormPow_conditionalWalk_component_le (H := 4) (M := 1)
    (P := fun _ : Fin J => P) (L := pairSide (P := P) s t Ls Lt)
    (X s Ls a) (Y t Lt b) (by decide) (pairSide_le s t Ls Lt hs ht)
    (fun x z => pairId s t (a x) (b z)) (graph s t hst Ls Lt hs ht a b)
    (fun x z _ => pairEquiv s t hst Ls Lt a b x z) (fun _ _ _ => rfl) hNu

/-- Actual `DenseRowRecipe.normalized`, with the terminal coordinate split off.
All spectator roles remain in `Γ`, including future-stage roles. The preparatory
child is a whole function on the same global rank environment. -/
@[expose] noncomputable def normalizedRequest [Fintype V] {k : ℕ} (D : ZMod P) (ident : V → ZMod P)
    (r : HierarchyTask.Request k (Fin J) (ZMod P)) (cutoff gate : ℝ → ℝ) (K : ℕ)
    (raw : Environment P J → Matrix V V ℝ)
    (prep : Environment P J → Matrix V V ℝ)
    (σ : Environment P J) (x y : V) : ℝ :=
  if h : Admissible r then
    let split := Equiv.piSplitAt r.terminal.role (fun _ : Fin J => FrameChannel P 4 1)
    DenseRowRecipe.normalized cutoff gate K r.terminal.rate
      (fun rest x => coordinate D r.source (rest ⟨r.source.role, h.1⟩) (ident x))
      (fun A v => coordinate D r.terminal A (ident v))
      (fun A v => coordinate D r.usage A (ident v)) (raw σ)
      (fun p => prep (split.symm (p.2, p.1)))
      ((split σ).2, (split σ).1) x y
  else 0

/-- The normalization split is exactly the single full-environment conditional
mean, not a product of two independent copies of the full environment. -/
theorem normalizer_full {k : ℕ} (D : ZMod P) (ident : V → ZMod P)
    (r : HierarchyTask.Request k (Fin J) (ZMod P)) (hr : Admissible r)
    (prep : Environment P J → Matrix V V ℝ) (x y : V) :
    let split := Equiv.piSplitAt r.terminal.role (fun _ : Fin J => FrameChannel P 4 1)
    CorrectionRowRecipe.normalizer
      (fun rest x => coordinate D r.source (rest ⟨r.source.role, hr.1⟩) (ident x))
      (fun A v => coordinate D r.usage A (ident v)) (fun p => prep (split.symm (p.2, p.1))) x y =
    rowSliceMean (fun σ v => r.source.retains (channels D) σ (ident v))
      (fun σ v => r.usage.retains (channels D) σ (ident v)) prep x y := by
  classical
  let e := (Equiv.piSplitAt r.terminal.role (fun _ : Fin J => FrameChannel P 4 1)).trans
    (Equiv.prodComm _ _)
  refine (Finset.expect_equiv e (fun σ => ?_) fun σ _ =>
    congrArg (fun τ => prep τ x y) (e.symm_apply_apply σ).symm).symm
  simp [mem_filter, mem_product, e, Equiv.piSplitAt_apply, coordinate,
    CorrectionRowTask.Channel.retains, channels, hr.2.1]

/-- Normalized-main formula on this client's actual single environment. Raw
ranks are evaluated before clipping; the denominator is the actual preparatory
conditional mean clipped to `[1 / 2, 1]`. -/
theorem normalizedRequest_formula [Fintype V] {k : ℕ} (D : ZMod P) (ident : V → ZMod P)
    (r : HierarchyTask.Request k (Fin J) (ZMod P)) (hr : Admissible r)
    (cutoff gate : ℝ → ℝ) (K : ℕ)
    (raw prep : Environment P J → Matrix V V ℝ)
    (σ : Environment P J) (x y : V) :
    normalizedRequest D ident r cutoff gate K raw prep σ x y =
      if r.usage.retains (channels D) σ (ident y) then
        cutoff (raw σ x y / r.terminal.rate) *
          rowGate gate K r.terminal.rate (raw σ)
            {v | r.terminal.retains (channels D) σ (ident v)} x /
          max (1 / 2) (min 1 (rowSliceMean
            (fun τ v => r.source.retains (channels D) τ (ident v))
            (fun τ v => r.usage.retains (channels D) τ (ident v)) prep x y))
      else 0 := by
  classical
  rw [normalizedRequest, dite_eq_left hr, DenseRowRecipe.normalized,
    normalizer_full D ident r hr prep x y]
  simp only [Equiv.piSplitAt_apply, coordinate, CorrectionRowTask.Channel.retains,
    channels, hr.2.1]
  congr 6

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

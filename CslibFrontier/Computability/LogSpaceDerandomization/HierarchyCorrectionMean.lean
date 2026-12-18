/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankCutoffs

/-!
# Genuine correction means on one H4 environment

The exact terminal split transports the source-conditioned uniform measure to all spectator
frames times the terminal frame. The target is the existing correction iterate on these
transported channels, with the genuine raw, preparation and final pilot children.
The true source and terminal rank use one stage grid rate; usage may use another grid rate,
including a strictly narrower slice. Nonzero padding, injective identifiers, an admissible rank
horizon and nonnegative substochastic C bounded by the stage rate remain explicit premises.
`genuine_request_mean_usage` derives the primitive usage marginal and cross-rate pair law,
then transports the joint preparation mean through the same split. It does not assemble the
entire recursive hierarchy or allow a sampling source rate different from the true stage.

The selected hierarchy construction/proofs are Samuel Schlesinger's; the split transport
and concrete request specialization are Christian Reitwiessner's original work. -/
public section
namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix
open Finset Cslib Cslib.Probability Matrix Cslib.LogSpaceDerandomization
  Cslib.LogSpaceDerandomization.HierarchyParams
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {P J : ℕ} [Fact P.Prime] {V : Type} [Fintype V]
  (HP : FourthRootHierarchyParams 16 1 16 32 8)
  (D : ZMod P) (ident : V → ZMod P)
  {n : ℕ} (r : HierarchyTask.Request n (Fin J) (ZMod P)) (hr : Admissible r)

/-- Inherited source coordinate on Γ, with its actual copy suffix. -/
@[expose] def splitSource (rest : Spectators P J r.terminal.role) (v : V) : Prop :=
  coordinate D r.source (rest ⟨r.source.role, hr.1⟩) (ident v)

/-- Terminal coordinate on Ζ, with its actual copy suffix. -/
@[expose] def splitTerminal (A : FrameChannel P 4 1) (v : V) : Prop :=
  coordinate D r.terminal A (ident v)

/-- Usage coordinate on the same terminal frame, at its own rate. -/
@[expose] def splitUsage (A : FrameChannel P 4 1) (v : V) : Prop :=
  coordinate D r.usage A (ident v)

omit [Fintype V] in
/-- Exact pushforward of source-conditioned uniform Ω to conditioned Γ times all Ζ.
No target or true-mean premise occurs in this finite-measure identity. -/
theorem source_expect_split (F : Environment P J → ℝ) (x : V) :
    (𝔼 σ ∈ ({σ | r.source.retains (channels D) σ (ident x)} : Finset _), F σ) =
      𝔼 p ∈ ({rest | splitSource D ident r hr rest x} : Finset _) ×ˢ
        (univ : Finset (FrameChannel P 4 1)), F ((terminalSplit r.terminal.role).symm p) := by
  refine Finset.expect_equiv (terminalSplit r.terminal.role) (fun σ => ?_)
    fun σ _ => by rw [Equiv.symm_apply_apply]
  simp [terminalSplit, splitSource, coordinate, CorrectionRowTask.Channel.retains, channels]

omit [Fintype V] in
/-- Projected-coordinate frame laws for Γ and Ζ at one common grid rate.
Both padded identifier maps are checked separately. -/
theorem split_channels (hD : D ≠ 0) (hid : Function.Injective ident)
    (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent)
    (hs : r.source.rate = rate k) (ht : r.terminal.rate = rate k) :
    RetentionChannels (splitSource D ident r hr) (splitTerminal D ident r)
      (rate k) (((side P k : ℝ) / P) ^ 4) 1 16 32 8 ∧
    RetentionChannels (splitTerminal D ident r) (splitSource D ident r hr)
      (rate k) (((side P k : ℝ) / P) ^ 4) 1 16 32 8 := by
  have hmix (s₁ s₂ : List (ZMod P)) :
      RetentionChannels
        (fun A v => frameRetains P 4 (side P k) A (CopyPadding.identifier D s₁ (ident v)))
        (fun A v => frameRetains P 4 (side P k) A (CopyPadding.identifier D s₂ (ident v)))
        (rate k) (((side P k : ℝ) / P) ^ 4) 1 16 32 8 :=
    have h₁ := frame_retention_of_injective ((CopyPadding.identifier_injective hD s₁).comp hid) H hk
    have h₂ := frame_retention_of_injective ((CopyPadding.identifier_injective hD s₂).comp hid) H hk
    ⟨h₁.dens_X, h₂.dens_Y, h₁.lower, h₁.upper, h₂.pair, h₁.tail⟩
  unfold splitSource splitTerminal coordinate
  simp only [hs, ht, semanticSide_grid]
  exact ⟨(hmix r.source.suffix r.terminal.suffix).pi_eval_left
      (⟨r.source.role, hr.1⟩ : {j : Fin J // j ≠ r.terminal.role}),
    (hmix r.terminal.suffix r.source.suffix).pi_eval_right
      (⟨r.source.role, hr.1⟩ : {j : Fin J // j ≠ r.terminal.role})⟩

omit [Fintype V] in
/-- Positivity of the frame marginal supplies an inhabited actual source slice. -/
theorem split_source_nonempty (hD : D ≠ 0) (hid : Function.Injective ident)
    (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent)
    (hs : r.source.rate = rate k) (ht : r.terminal.rate = rate k) (x : V) :
    ({rest | splitSource D ident r hr rest x} : Finset _).Nonempty := by
  have hh := split_channels D ident r hr hD hid H hk hs ht
  have hd' : 0 < (dens {rest | splitSource D ident r hr rest x} : ℝ) := by
    rw [hh.1.dens_X x]
    linarith [hh.1.lower, rate_pos k]
  exact Finset.dens_pos.mp (by exact_mod_cast hd')

/-- Genuine earlier raw child C+E_i C in matrix units, using the actual split channels. -/
@[expose] def genuineRaw (C : Matrix V V ℝ) (i : ℕ) : Matrix V V ℝ :=
  HP.toHierarchyParams.correctionInput (splitSource D ident r hr) (splitTerminal D ident r)
    r.terminal.rate C i

/-- Genuine preparation child pulled back from Γ×Ζ to the single Ω. -/
@[expose] def genuinePrep (C : Matrix V V ℝ) (i : ℕ) (σ : Environment P J) : Matrix V V ℝ :=
  CorrectionRowRecipe.preparation (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff
    (polynomialPrepCutoff4 HP.θ) HP.ρ HP.K HP.incomingCap r.terminal.rate
    (splitSource D ident r hr) (splitTerminal D ident r)
    (genuineRaw HP D ident r hr C i) (terminalSplit r.terminal.role σ)

/-- The final genuine pilot maximum, not an arbitrary multiplier callback. -/
@[expose] def genuineMaximum (C : Matrix V V ℝ) : V → ℝ :=
  PilotTask.value HP.toHierarchyParams (splitSource D ident r hr) (splitTerminal D ident r)
    r.terminal.rate C (.maximum HP.k)

/-- Transport arbitrary fixed raw and pilot children and a preparatory function through
all spectator coordinates. Its denominator is the joint source/usage mean on this split. -/
theorem correctionRequest_eq_split (raw : Matrix V V ℝ)
    (prep : Spectators P J r.terminal.role × FrameChannel P 4 1 → Matrix V V ℝ)
    (maximum : V → ℝ) (σ : Environment P J) (x y : V) :
    correctionRequest D ident r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
      HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
      (fun _ => raw) (fun σ => prep (terminalSplit r.terminal.role σ))
      (fun _ => maximum) σ x y =
    CorrectionRowRecipe.normalized (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
      HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap r.terminal.rate
      (splitSource D ident r hr) (splitTerminal D ident r) (splitUsage D ident r)
      raw prep maximum (terminalSplit r.terminal.role σ) x y := by
  simp only [correctionRequest, dite_eq_left hr]
  have hprep : (fun p => prep (terminalSplit r.terminal.role
      ((Equiv.piSplitAt r.terminal.role (fun _ : Fin J => FrameChannel P 4 1)).symm (p.2, p.1)))) =
      prep := funext fun p => by simp [terminalSplit]
  rw [hprep]
  rfl

/-- Pointwise actual-request identification, including the exact split, padding and usage.
Source and usage rates are independent of the terminal rank rate. -/
theorem genuine_request_eq
    (C : Matrix V V ℝ) (i : ℕ) (σ : Environment P J) (x y : V) :
    correctionRequest D ident r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
      HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
      (fun _ => genuineRaw HP D ident r hr C i) (genuinePrep HP D ident r hr C i)
      (fun _ => genuineMaximum HP D ident r hr C) σ x y =
    CorrectionRowRecipe.normalized (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
      HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap r.terminal.rate
      (splitSource D ident r hr) (splitTerminal D ident r) (splitUsage D ident r)
      (genuineRaw HP D ident r hr C i)
      (CorrectionRowRecipe.preparation (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff
        (polynomialPrepCutoff4 HP.θ) HP.ρ HP.K HP.incomingCap r.terminal.rate
        (splitSource D ident r hr) (splitTerminal D ident r) (genuineRaw HP D ident r hr C i))
      (genuineMaximum HP D ident r hr C) (terminalSplit r.terminal.role σ) x y :=
  correctionRequest_eq_split HP D ident r hr _ _ _ σ x y

omit [Fintype V] in
/-- Actual marginal of the usage coordinate, without identifying its rate with the rank. -/
theorem split_usage_density {u : ℕ} (hu : r.usage.rate = rate u) (y : V) :
    (dens {A | splitUsage D ident r A y} : ℝ) = (((side P u : ℝ) / P) ^ 4) := by
  have hd := density (P := P) (J := 1) 0 (side P u) (side_le P u)
    (CopyPadding.identifier D r.usage.suffix (ident y))
  rw [dens_filter_pi_eval (0 : Fin 1) (fun A : FrameChannel P 4 1 =>
    frameRetains P 4 (side P u) A (CopyPadding.identifier D r.usage.suffix (ident y)))] at hd
  simpa only [splitUsage, coordinate, hu, semanticSide_grid] using hd

omit [Fintype V] in
include hr in
/-- The frame cross-rate pair count survives the exact terminal split. Usage can have
any grid rate; only the rank exponent needs finite-horizon admissibility. -/
theorem split_usage_pair (hD : D ≠ 0) (hid : Function.Injective ident)
    (H : Horizon P) {k u : ℕ} (hk : k ≤ H.maxExponent)
    (ht : r.terminal.rate = rate k) (hu : r.usage.rate = rate u)
    (y w : V) (hwy : w ≠ y) :
    (#{A | splitUsage D ident r A y ∧ splitTerminal D ident r A w} : ℝ) ≤
      32 * r.terminal.rate * #{A | splitUsage D ident r A y} := by
  have hne := ((CopyPadding.identifier_injective hD r.terminal.suffix).comp hid).ne hwy
  have hp := frame_pair_density H hk (side P u) (side_le P u) hne
  apply card_filter_and_le_of_dens_le
  simpa only [splitUsage, splitTerminal, coordinate, hu, ht, hr.2.2,
    semanticSide_grid, Function.comp_apply, and_comm] using hp

/-- Shared single-`Ω` correction-mean transport for an arbitrary true-stage source predicate `Xs`
paired with the actual sampling source `splitSource`. Both `genuine_request_mean_usage` and
`source_request_mean` specialize this transport. -/
theorem request_mean_of_source
    (Xs : Spectators P J r.terminal.role → V → Prop) [∀ a v, Decidable (Xs a v)]
    (hD : D ≠ 0) (hid : Function.Injective ident) (H : Horizon P)
    {k u : ℕ} (hk : k ≤ H.maxExponent)
    (ht : r.terminal.rate = rate k) (hu : r.usage.rate = rate u)
    (hh : RetentionChannels Xs (splitTerminal D ident r)
        (rate k) (((side P k : ℝ) / P) ^ 4) 1 16 32 8 ∧
      RetentionChannels (splitTerminal D ident r) Xs
        (rate k) (((side P k : ℝ) / P) ^ 4) 1 16 32 8)
    (hsrc : ∀ x w, w ≠ x →
      (#{a | splitSource D ident r hr a x ∧ splitSource D ident r hr a w} : ℝ) ≤
        32 * r.terminal.rate * #{a | splitSource D ident r hr a x})
    (C : Matrix V V ℝ) (hC : ∀ x y, 0 ≤ C x y) (hC1 : C *ᵥ 1 ≤ 1)
    (hCf : ∀ x y, C x y ≤ r.terminal.rate) {i : ℕ} (hi : i < HP.k)
    {x : V} (hx : ({a | splitSource D ident r hr a x} : Finset _).Nonempty) (y : V) :
    let raw := HP.toHierarchyParams.correctionInput Xs (splitTerminal D ident r)
      r.terminal.rate C i
    let prep := fun σ => CorrectionRowRecipe.preparation (polynomialAuxCutoff4 HP.θ)
      HP.incomingCutoff (polynomialPrepCutoff4 HP.θ) HP.ρ HP.K HP.incomingCap r.terminal.rate
      (splitSource D ident r hr) (splitTerminal D ident r) raw
      (terminalSplit r.terminal.role σ)
    let maxV := PilotTask.value HP.toHierarchyParams Xs (splitTerminal D ident r)
      r.terminal.rate C (.maximum HP.k)
    (𝔼 σ ∈ ({σ | r.source.retains (channels D) σ (ident x)} : Finset _),
      (r.terminal.rate / (dens {σ : Environment P J |
        r.usage.retains (channels D) σ (ident y)} : ℝ)) *
        correctionRequest D ident r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
          HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
          (fun _ => raw) prep (fun _ => maxV) σ x y) =
      HP.toHierarchyParams.correctionIter Xs (splitTerminal D ident r)
        r.terminal.rate C (i + 1) x y := by
  intro raw prep maxV
  rw [← ht] at hh
  have hf : 0 < r.terminal.rate := ht ▸ rate_pos k
  have hπ : 0 < (((side P k : ℝ) / P) ^ 4) := by linarith [hh.1.lower]
  have huπ : 0 < (((side P u : ℝ) / P) ^ 4) := by have := (Fact.out : P.Prime).pos; positivity
  let A := HP.correctionSampling Xs (splitTerminal D ident r) hh.1 hh.2 hf hπ hC hC1 hi
  let B := A.withSource (splitSource D ident r hr) fun a w hw => by
    rw [show A.p = 32 * r.terminal.rate from HP.selected_p _ _ hh.1 hh.2 hf hπ hC hC1 hi]
    exact hsrc a w hw
  let T := B.withUsage (splitUsage D ident r) _ huπ (split_usage_density D ident r hu) (by
    change ∀ z w, w ≠ z → _ ≤ A.c * r.terminal.rate * _
    rw [show A.c = 32 from HP.selected_c _ _ hh.1 hh.2 hf hπ hC hC1 hi]
    exact split_usage_pair D ident r hr hD hid H hk ht hu)
  have hm := T.expect_normalizedRecipe hf hC hC1 hCf hi.le hx y
  unfold HierarchyParams.CorrectionSampling.normalizedRecipe
    HierarchyParams.CorrectionSampling.preparationRecipe at hm
  rw [channel_density D r.usage u hu, source_expect_split D ident r hr]
  dsimp only [prep]
  simp_rw [correctionRequest_eq_split HP D ident r hr raw _ maxV, Equiv.apply_symm_apply]
  simpa only [T, B, HierarchyParams.CorrectionSampling.withUsage_π,
    HierarchyParams.CorrectionSampling.withUsage_I,
    HierarchyParams.CorrectionSampling.withUsage_τ,
    HierarchyParams.CorrectionSampling.withUsage_h,
    HierarchyParams.CorrectionSampling.withUsage_ρ,
    HierarchyParams.CorrectionSampling.withUsage_K,
    HierarchyParams.CorrectionSampling.withUsage_Kc,
    HierarchyParams.CorrectionSampling.withSource,
    A, FourthRootHierarchyParams.selected_I, FourthRootHierarchyParams.selected_τ,
    FourthRootHierarchyParams.selected_h, FourthRootHierarchyParams.selected_ρ,
    FourthRootHierarchyParams.selected_K, FourthRootHierarchyParams.selected_Kc] using hm

/-- Genuine single-Ω correction mean with a separate usage grid rate. The true stage
source/rank remain fixed at k; the usage slice can be strictly narrower. Primitive frame
marginals and cross-rate counts replace only the usage laws of the existing sampler.
The preparation is averaged jointly over the actual source and usage slices. -/
theorem genuine_request_mean_usage (hD : D ≠ 0) (hid : Function.Injective ident)
    (H : Horizon P) {k u : ℕ} (hk : k ≤ H.maxExponent)
    (hs : r.source.rate = rate k) (ht : r.terminal.rate = rate k)
    (hu : r.usage.rate = rate u)
    (C : Matrix V V ℝ) (hC : ∀ x y, 0 ≤ C x y) (hC1 : C *ᵥ 1 ≤ 1)
    (hCf : ∀ x y, C x y ≤ r.terminal.rate) {i : ℕ} (hi : i < HP.k) (x y : V) :
    (𝔼 σ ∈ ({σ | r.source.retains (channels D) σ (ident x)} : Finset _),
      (r.terminal.rate / (dens {σ : Environment P J |
        r.usage.retains (channels D) σ (ident y)} : ℝ)) *
        correctionRequest D ident r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
          HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
          (fun _ => genuineRaw HP D ident r hr C i) (genuinePrep HP D ident r hr C i)
          (fun _ => genuineMaximum HP D ident r hr C) σ x y) =
      HP.toHierarchyParams.correctionIter (splitSource D ident r hr) (splitTerminal D ident r)
        r.terminal.rate C (i + 1) x y := by
  have hh := split_channels D ident r hr hD hid H hk hs ht
  exact request_mean_of_source HP D ident r hr (splitSource D ident r hr) hD hid H hk ht hu hh
    (fun a w hw => card_filter_and_le_of_dens_le (by
      simpa only [ht, and_comm] using hh.2.pair w a hw))
    C hC hC1 hCf hi (split_source_nonempty D ident r hr hD hid H hk hs ht x) y

/-- The scale uses the measured usage density on the actual single Ω, and source
inhabitedness is derived. The mean target is the genuine actual correction recurrence. -/
theorem genuine_request_mean_density (hD : D ≠ 0) (hid : Function.Injective ident)
    (H : Horizon P) {k : ℕ} (hk : k ≤ H.maxExponent)
    (hs : r.source.rate = rate k) (ht : r.terminal.rate = rate k)
    (hu : r.usage.rate = r.terminal.rate)
    (C : Matrix V V ℝ) (hC : ∀ x y, 0 ≤ C x y) (hC1 : C *ᵥ 1 ≤ 1)
    (hCf : ∀ x y, C x y ≤ r.terminal.rate) {i : ℕ} (hi : i < HP.k) (x y : V) :
    (𝔼 σ ∈ ({σ | r.source.retains (channels D) σ (ident x)} : Finset _),
      (r.terminal.rate / (dens {σ : Environment P J |
        r.usage.retains (channels D) σ (ident y)} : ℝ)) *
        correctionRequest D ident r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
          HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
          (fun _ => genuineRaw HP D ident r hr C i) (genuinePrep HP D ident r hr C i)
          (fun _ => genuineMaximum HP D ident r hr C) σ x y) =
      HP.toHierarchyParams.correctionIter (splitSource D ident r hr) (splitTerminal D ident r)
        r.terminal.rate C (i + 1) x y :=
  genuine_request_mean_usage HP D ident r hr hD hid H hk hs ht (hu.trans ht) C hC hC1 hCf hi x y

end
end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.InitialPilotDirectCorrection
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyPilotStability
import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyCorrectionRawStability

/-!
# Computed normalized child of the first positive pilot correction

Preparation recomputes the actual incoming recipe on the completed RAW table and
then runs the conditional walk on the inherited source/usage slice. Normalization
consumes this computed preparation, the completed RAW table and the clipped initial
maximum, all on the original environment. No true-input preparation oracle is used.

The direct `pilotCorrection` constructor and RAW allocation live in
`InitialPilotDirectCorrection` (which does not depend on `HierarchyPilotStability`); this
module handles the stochastic `pilotNormalized` child, its normalizer stationarity, its
RAW/detector root-moment bounds, and its allocated single-bin accuracy against the original
true normalized request. `InitialPilotCompleted` separately completes its outer walk to the
canonical first correction under common source/rank/usage rates; recursive closure remains open.

## Main definitions

* `initialPilotPreparation`: the incoming recipe computed from completed RAW.
* `initialPilotPreparationWalk`: its actual source/usage conditional walk.
* `initialPilotNormalized`: the actual normalized pilot child.

## Main results

* `initialPilotPreparationWalk_mean`: exact stationarity of its original normalizer.
* `initialPilotNormalized_eq_unwalked`: walking preparation preserves the normalized child.
* `initialPilotNormalized_root_moment`: pre-walk preparation perturbation bound.
* `initialPilotNormalized_raw_detector_moment`: RAW and detector payments without PREP noise.
* `initialPilotNormalized_accuracy`: allocated normalized-child accuracy.
-/
public section
noncomputable section
open Finset Cslib Cslib.Probability
open scoped BigOperators
namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix
attribute [local instance] Classical.propDecidable
variable {P J : ℕ} [Fact P.Prime]

/-- The selected incoming preparation is recomputed from the completed lower RAW call.
Both finite rank sets retain their actual roles, sides and copy suffixes. -/
@[expose] def initialPilotPreparation
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ) (rawSteps : ℕ)
    (σ : Environment P J) : Matrix (ZMod P) (ZMod P) ℝ :=
  correctionPrep (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.K
    HP.incomingCap (rate kt)
    (initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps σ)
    (polynomialPrepCutoff4 HP.θ) HP.ρ
    {x | X R.source (side P ks) (CopyPadding.identifier D ss) σ x}
    {y | Y R.terminal (side P kt) (CopyPadding.identifier D st) σ y}

/-- The preparatory child uses the actual full-coordinate H4 conditional walk.
Its input is the recipe of the computed RAW table, rather than preparation of a true value. -/
@[expose] def initialPilotPreparationWalk
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ) (rawSteps prepSteps : ℕ) :=
  conditionalWalk (X R.source (side P ks) (CopyPadding.identifier D ss))
    (Y R.terminal (side P kt) (CopyPadding.identifier D st))
    (graph R.source R.terminal R.source_terminal (side P ks) (side P kt)
      (side_le P ks) (side_le P kt) (CopyPadding.identifier D ss)
      (CopyPadding.identifier D st)) (fun _ _ => prepSteps)
    (initialPilotPreparation HP D R bin ks kt kb ss st cutoff h C rawSteps)

/-- The actual preparation walk preserves the original joint source/usage normalizer.
This is stationarity on the same full environment, without a pointwise PREP limit. -/
theorem initialPilotPreparationWalk_mean
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ) (rawSteps prepSteps : ℕ)
    (x y : ZMod P) :
    rowSliceMean (X R.source (side P ks) (CopyPadding.identifier D ss))
      (Y R.terminal (side P kt) (CopyPadding.identifier D st))
      (initialPilotPreparationWalk HP D R bin ks kt kb ss st cutoff h C rawSteps prepSteps)
      x y =
    rowSliceMean (X R.source (side P ks) (CopyPadding.identifier D ss))
      (Y R.terminal (side P kt) (CopyPadding.identifier D st))
      (initialPilotPreparation HP D R bin ks kt kb ss st cutoff h C rawSteps) x y :=
  rowSliceMean_conditionalWalk _ _ _ _ _ x y

/-- The actual first normalized pilot child, including its computed preparation and
literal conditional source/usage normalizer. Usage equals the stage rate in this fragment. -/
@[expose] def initialPilotNormalized
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ)
    (rawSteps prepSteps detectorSteps : ℕ) :=
  let r : HierarchyTask.Request HP.k (Fin J) (ZMod P) :=
    ⟨.row 0 (.pilotNormalized ⟨0, HP.k_pos⟩), gridChannel R.source ks ss,
      gridChannel R.terminal kt st, gridChannel R.terminal kt st⟩
  correctionRequest D id r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
    HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
    (initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps)
    (initialPilotPreparationWalk HP D R bin ks kt kb ss st cutoff h C rawSteps prepSteps)
    (fun _ => initialPilotMaximum HP D R bin ks kt kb ss st cutoff h C detectorSteps)

/-- Walking preparation changes no value of the actual normalized child: the request
uses only its stationary source/usage mean. The walk itself is still computed. -/
theorem initialPilotNormalized_eq_unwalked
    (HP : FourthRootHierarchyParams 16 1 16 32 8) (D : ZMod P) (R : RoleProfile J)
    (bin ks kt kb : ℕ) (ss st : List (ZMod P))
    (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ)
    (rawSteps prepSteps detectorSteps : ℕ) (σ : Environment P J) (x y : ZMod P) :
    let r : HierarchyTask.Request HP.k (Fin J) (ZMod P) :=
      ⟨.row 0 (.pilotNormalized ⟨0, HP.k_pos⟩), gridChannel R.source ks ss,
        gridChannel R.terminal kt st, gridChannel R.terminal kt st⟩
    initialPilotNormalized HP D R bin ks kt kb ss st cutoff h C
      rawSteps prepSteps detectorSteps σ x y =
    correctionRequest D id r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
      HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
      (initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps)
      (initialPilotPreparation HP D R bin ks kt kb ss st cutoff h C rawSteps)
      (fun _ => initialPilotMaximum HP D R bin ks kt kb ss st cutoff h C detectorSteps)
      σ x y := by
  intro r
  apply correctionRequest_congr_normalizer D id r ⟨R.source_terminal, rfl, rfl⟩
  have hm := initialPilotPreparationWalk_mean HP D R bin ks kt kb ss st cutoff h C
    rawSteps prepSteps x y
  have he : ({σ : Environment P J | r.source.retains (channels D) σ (id x) ∧
      r.usage.retains (channels D) σ (id y)} : Finset _) =
      ({σ | X R.source (side P ks) (CopyPadding.identifier D ss) σ x ∧
        Y R.terminal (side P kt) (CopyPadding.identifier D st) σ y} : Finset _) := by
    ext σ
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, r, gridChannel,
      CorrectionRowTask.Channel.retains, channels, semanticSide_grid, X, Y, id_eq]
  unfold rowSliceMean at hm ⊢
  rw [he]
  exact hm

/-- Shared root-moment reduction for the first normalized pilot child with an arbitrary
preparation function `prep`. -/
private theorem initialPilotNormalized_root_moment_of_prep
    (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ Cr Cp Cm : ℝ, 0 ≤ Cr ∧ 0 ≤ Cp ∧ 0 ≤ Cm ∧
    ∀ (P J : ℕ) [Fact P.Prime] (D : ZMod P) (R : RoleProfile J)
      (bin ks kt kb : ℕ) (ss st : List (ZMod P))
      (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ)
      (rawSteps detectorSteps : ℕ) (prep : Environment P J → Matrix (ZMod P) (ZMod P) ℝ),
    let r : HierarchyTask.Request HP.k (Fin J) (ZMod P) :=
      ⟨.row 0 (.pilotNormalized ⟨0, HP.k_pos⟩), gridChannel R.source ks ss,
        gridChannel R.terminal kt st, gridChannel R.terminal kt st⟩
    let X := fun σ v => r.source.retains (channels D) σ (id v)
    let Y := fun σ v => r.terminal.retains (channels D) σ (id v)
    let truePrep := fun σ => correctionPrep (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff
      HP.K HP.incomingCap (rate kt) C (polynomialPrepCutoff4 HP.θ) HP.ρ
      {v | X σ v} {v | Y σ v}
    rootDistPow 4 P (rate ks) X Y
      (correctionRequest D id r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
        HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
        (initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps) prep
        (fun _ => initialPilotMaximum HP D R bin ks kt kb ss st cutoff h C detectorSteps))
      (correctionRequest D id r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
        HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
        (fun _ => C) truePrep
        (fun _ => PilotRowRecipe.maximum 0 (initialTrueDetector HP D R ks kt ss st C))) ≤
    64 * (((Cr / rate kt) ^ 4 * (P : ℝ) ^ 2) *
      rowNormPow 4 P (rate ks) X Y (fun σ x y =>
        initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps σ x y - C x y) +
      Cp ^ 4 * rowNormPow 4 P (rate ks) X Y (fun σ x y => prep σ x y - truePrep σ x y) +
      Cm ^ 4 * rowNormPow 4 P (rate ks) X Y (fun _ _ y =>
        initialPilotDetector HP D R bin ks kt kb ss st cutoff h C detectorSteps y -
          initialTrueDetector HP D R ks kt ss st C y)) := by
  obtain ⟨Cr, Cp, Cm, hCr, hCp, hCm, hc⟩ := correctionRequest_pilot_children_root_moment HP
  refine ⟨Cr, Cp, Cm, hCr, hCp, hCm, ?_⟩
  intro P J inst D R bin ks kt kb ss st cutoff h C rawSteps detectorSteps prep r X Y truePrep
  have hr : Admissible r := ⟨R.source_terminal, rfl, rfl⟩
  have hp := hc P J (ZMod P) HP.k D id r hr (rate_pos kt) _ HP.incomingCap_pos
    (initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps) (fun _ => C)
    prep truePrep (fun _ _ => 0)
    (fun _ => initialPilotDetector HP D R bin ks kt kb ss st cutoff h C detectorSteps)
    (fun _ _ => 0) (fun _ => initialTrueDetector HP D R ks kt ss st C)
    P (rate ks) (by positivity) (fun _ _ hy => hy)
  have hz : rowNormPow 4 P (rate ks)
      (fun σ v => r.source.retains (channels D) σ (id v))
      (fun σ v => r.terminal.retains (channels D) σ (id v)) (fun _ _ _ => (0 : ℝ)) = 0 := by
    simp [rowNormPow]
  simp only [sub_self, ZMod.card] at hp
  rw [hz, zero_add] at hp
  simpa only [initialPilotMaximum, X, Y, r, gridChannel, ← Pi.zero_def] using hp

/-- Optional coarse bound using the walked preparation error. Its pointwise PREP
moment need not decay; `initialPilotNormalized_accuracy` instead uses exact normalizer
stationarity and pays only the pre-walk RAW perturbation. -/
theorem initialPilotNormalized_root_moment_coarse
    (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ Cr Cp Cm : ℝ, 0 ≤ Cr ∧ 0 ≤ Cp ∧ 0 ≤ Cm ∧
    ∀ (P J : ℕ) [Fact P.Prime] (D : ZMod P) (R : RoleProfile J)
      (bin ks kt kb : ℕ) (ss st : List (ZMod P))
      (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ)
      (rawSteps prepSteps detectorSteps : ℕ),
    let r : HierarchyTask.Request HP.k (Fin J) (ZMod P) :=
      ⟨.row 0 (.pilotNormalized ⟨0, HP.k_pos⟩), gridChannel R.source ks ss,
        gridChannel R.terminal kt st, gridChannel R.terminal kt st⟩
    let X := fun σ v => r.source.retains (channels D) σ (id v)
    let Y := fun σ v => r.terminal.retains (channels D) σ (id v)
    let truePrep := fun σ => correctionPrep (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff
      HP.K HP.incomingCap (rate kt) C (polynomialPrepCutoff4 HP.θ) HP.ρ
      {v | X σ v} {v | Y σ v}
    rootDistPow 4 P (rate ks) X Y
      (initialPilotNormalized HP D R bin ks kt kb ss st cutoff h C
        rawSteps prepSteps detectorSteps)
      (correctionRequest D id r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
        HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
        (fun _ => C) truePrep
        (fun _ => PilotRowRecipe.maximum 0 (initialTrueDetector HP D R ks kt ss st C))) ≤
    64 * (((Cr / rate kt) ^ 4 * (P : ℝ) ^ 2) *
      rowNormPow 4 P (rate ks) X Y (fun σ x y =>
        initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps σ x y - C x y) +
      Cp ^ 4 * rowNormPow 4 P (rate ks) X Y (fun σ x y =>
        initialPilotPreparationWalk HP D R bin ks kt kb ss st cutoff h C
          rawSteps prepSteps σ x y - truePrep σ x y) +
      Cm ^ 4 * rowNormPow 4 P (rate ks) X Y (fun _ _ y =>
        initialPilotDetector HP D R bin ks kt kb ss st cutoff h C detectorSteps y -
          initialTrueDetector HP D R ks kt ss st C y)) := by
  obtain ⟨Cr, Cp, Cm, hCr, hCp, hCm, hprep⟩ := initialPilotNormalized_root_moment_of_prep HP
  exact ⟨Cr, Cp, Cm, hCr, hCp, hCm, fun P J _ D R bin ks kt kb ss st cutoff h C
      rawSteps prepSteps detectorSteps =>
    hprep P J D R bin ks kt kb ss st cutoff h C rawSteps detectorSteps
      (initialPilotPreparationWalk HP D R bin ks kt kb ss st cutoff h C rawSteps prepSteps)⟩

/-- The normalized child pays only the pre-walk preparation perturbation.
Stationarity removes preparation-walk noise from the normalizer exactly. This local
bound is suitable for RAW allocation; the coarse pointwise PREP bound is optional. -/
theorem initialPilotNormalized_root_moment
    (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ Cr Cp Cm : ℝ, 0 ≤ Cr ∧ 0 ≤ Cp ∧ 0 ≤ Cm ∧
    ∀ (P J : ℕ) [Fact P.Prime] (D : ZMod P) (R : RoleProfile J)
      (bin ks kt kb : ℕ) (ss st : List (ZMod P))
      (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ)
      (rawSteps prepSteps detectorSteps : ℕ),
    let r : HierarchyTask.Request HP.k (Fin J) (ZMod P) :=
      ⟨.row 0 (.pilotNormalized ⟨0, HP.k_pos⟩), gridChannel R.source ks ss,
        gridChannel R.terminal kt st, gridChannel R.terminal kt st⟩
    let X := fun σ v => r.source.retains (channels D) σ (id v)
    let Y := fun σ v => r.terminal.retains (channels D) σ (id v)
    let truePrep := fun σ => correctionPrep (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff
      HP.K HP.incomingCap (rate kt) C (polynomialPrepCutoff4 HP.θ) HP.ρ
      {v | X σ v} {v | Y σ v}
    rootDistPow 4 P (rate ks) X Y
      (initialPilotNormalized HP D R bin ks kt kb ss st cutoff h C
        rawSteps prepSteps detectorSteps)
      (correctionRequest D id r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
        HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
        (fun _ => C) truePrep
        (fun _ => PilotRowRecipe.maximum 0 (initialTrueDetector HP D R ks kt ss st C))) ≤
    64 * (((Cr / rate kt) ^ 4 * (P : ℝ) ^ 2) *
      rowNormPow 4 P (rate ks) X Y (fun σ x y =>
        initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps σ x y - C x y) +
      Cp ^ 4 * rowNormPow 4 P (rate ks) X Y (fun σ x y =>
        initialPilotPreparation HP D R bin ks kt kb ss st cutoff h C
          rawSteps σ x y - truePrep σ x y) +
      Cm ^ 4 * rowNormPow 4 P (rate ks) X Y (fun _ _ y =>
        initialPilotDetector HP D R bin ks kt kb ss st cutoff h C detectorSteps y -
          initialTrueDetector HP D R ks kt ss st C y)) := by
  obtain ⟨Cr, Cp, Cm, hCr, hCp, hCm, hprep⟩ := initialPilotNormalized_root_moment_of_prep HP
  refine ⟨Cr, Cp, Cm, hCr, hCp, hCm, fun P J _ D R bin ks kt kb ss st cutoff h C
      rawSteps prepSteps detectorSteps => ?_⟩
  have heq : initialPilotNormalized HP D R bin ks kt kb ss st cutoff h C
      rawSteps prepSteps detectorSteps =
      correctionRequest D id
        ⟨.row 0 (.pilotNormalized ⟨0, HP.k_pos⟩), gridChannel R.source ks ss,
          gridChannel R.terminal kt st, gridChannel R.terminal kt st⟩
        (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
        HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
        (initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps)
        (initialPilotPreparation HP D R bin ks kt kb ss st cutoff h C rawSteps)
        (fun _ => initialPilotMaximum HP D R bin ks kt kb ss st cutoff h C detectorSteps) :=
    funext fun σ => funext fun x => funext fun y =>
      initialPilotNormalized_eq_unwalked HP D R bin ks kt kb ss st cutoff h C
        rawSteps prepSteps detectorSteps σ x y
  dsimp only
  rw [heq]
  exact hprep P J D R bin ks kt kb ss st cutoff h C rawSteps detectorSteps
    (initialPilotPreparation HP D R bin ks kt kb ss st cutoff h C rawSteps)

/-- Logical and `Finset`-filter equivalence between `gridChannel` retention and the
direct `X` / `Y` masks on `Environment P J`. -/
private theorem gridChannel_retains_equiv
    (D : ZMod P) (R : RoleProfile J) (ks kt : ℕ) (ss st : List (ZMod P)) :
    (∀ σ x, (gridChannel R.source ks ss).retains (channels D) σ (id x) ↔
      X R.source (side P ks) (CopyPadding.identifier D ss) σ x) ∧
    (∀ σ y, (gridChannel R.terminal kt st).retains (channels D) σ (id y) ↔
      Y R.terminal (side P kt) (CopyPadding.identifier D st) σ y) ∧
    (∀ σ, ({v | (gridChannel R.source ks ss).retains (channels D) σ (id v)} : Finset (ZMod P)) =
      ({x | X R.source (side P ks) (CopyPadding.identifier D ss) σ x} : Finset (ZMod P))) ∧
    (∀ σ, ({v | (gridChannel R.terminal kt st).retains (channels D) σ (id v)} : Finset (ZMod P)) =
      ({y | Y R.terminal (side P kt) (CopyPadding.identifier D st) σ y} : Finset (ZMod P))) := by
  have h (role : Fin J) (k : ℕ) (s : List (ZMod P)) (σ : Environment P J) (v : ZMod P) :
      (gridChannel role k s).retains (channels D) σ (id v) ↔
        frameRetains P 4 (side P k) (σ role) (CopyPadding.identifier D s v) := by
    simp only [gridChannel, CorrectionRowTask.Channel.retains, channels, semanticSide_grid, id_eq]
  exact ⟨h R.source ks ss, h R.terminal kt st,
    fun σ => Finset.filter_congr fun v _ => h R.source ks ss σ v,
    fun σ => Finset.filter_congr fun v _ => h R.terminal kt st σ v⟩

/-- The actual normalized child is paid only by its computed RAW and detector errors.
Preparation is removed by same-slice stationarity and its actual RAW perturbation;
conditional Jensen and rectangle maxima pay explicit width/rate costs. -/
theorem initialPilotNormalized_raw_detector_moment
    (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ Cr Cp Cm Lp : ℝ, 0 ≤ Cr ∧ 0 ≤ Cp ∧ 0 ≤ Cm ∧ 0 ≤ Lp ∧
    ∀ (P J : ℕ) [Fact P.Prime] (D : ZMod P) (R : RoleProfile J)
      (bin ks kt kb : ℕ) (ss st : List (ZMod P))
      (cutoff h : ℝ → ℝ) (C : Matrix (ZMod P) (ZMod P) ℝ)
      (rawSteps prepSteps detectorSteps : ℕ),
    let r : HierarchyTask.Request HP.k (Fin J) (ZMod P) :=
      ⟨.row 0 (.pilotNormalized ⟨0, HP.k_pos⟩), gridChannel R.source ks ss,
        gridChannel R.terminal kt st, gridChannel R.terminal kt st⟩
    let X := fun σ v => r.source.retains (channels D) σ (id v)
    let Y := fun σ v => r.terminal.retains (channels D) σ (id v)
    let truePrep := fun σ => correctionPrep (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff
      HP.K HP.incomingCap (rate kt) C (polynomialPrepCutoff4 HP.θ) HP.ρ
      {v | X σ v} {v | Y σ v}
    rootDistPow 4 P (rate ks) X Y
      (initialPilotNormalized HP D R bin ks kt kb ss st cutoff h C
        rawSteps prepSteps detectorSteps)
      (correctionRequest D id r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
        HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
        (fun _ => C) truePrep
        (fun _ => PilotRowRecipe.maximum 0 (initialTrueDetector HP D R ks kt ss st C))) ≤
    64 * ((((Cr / rate kt) ^ 4 + Cp ^ 4 * (Lp / rate kt) ^ 4) * (P : ℝ) ^ 2) *
      rowNormPow 4 P (rate ks) X Y (fun σ x y =>
        initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps σ x y - C x y) +
      Cm ^ 4 * rowNormPow 4 P (rate ks) X Y (fun _ _ y =>
        initialPilotDetector HP D R bin ks kt kb ss st cutoff h C detectorSteps y -
          initialTrueDetector HP D R ks kt ss st C y)) := by
  obtain ⟨Cr, Cp, Cm, hCr, hCp, hCm, hc⟩ := initialPilotNormalized_root_moment HP
  obtain ⟨Lp, hLp, hp⟩ := HP.correction_preparation_row_moment
  refine ⟨Cr, Cp, Cm, Lp, hCr, hCp, hCm, hLp, ?_⟩
  intro P J inst D R bin ks kt kb ss st cutoff h C rawSteps prepSteps detectorSteps r X Y truePrep
  have hprep := hp (Environment P J) (ZMod P)
    (H4RankEnvironment.X R.source (side P ks) (CopyPadding.identifier D ss))
    (H4RankEnvironment.Y R.terminal (side P kt) (CopyPadding.identifier D st))
    _ HP.incomingCap_pos _ (rate_pos kt)
    (initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps) (fun _ => C)
    P (rate ks) (by positivity)
  obtain ⟨hXiff, hYiff, hsetX, hsetY⟩ := gridChannel_retains_equiv D R ks kt ss st
  have hprep' : rowNormPow 4 P (rate ks) X Y (fun σ x y =>
      initialPilotPreparation HP D R bin ks kt kb ss st cutoff h C rawSteps σ x y -
        truePrep σ x y) ≤
      (Lp / rate kt) ^ 4 * (P : ℝ) ^ 2 *
        rowNormPow 4 P (rate ks) X Y (fun σ x y =>
          initialPilotWalk HP D R bin ks kt kb ss st cutoff h C rawSteps σ x y - C x y) := by
    rw [rowNormPow_congr_masks (fun σ x => (hXiff σ x).symm) (fun σ y => (hYiff σ y).symm),
      rowNormPow_congr_masks (fun σ x => (hXiff σ x).symm) (fun σ y => (hYiff σ y).symm)] at hprep
    simpa only [initialPilotPreparation, truePrep, X, Y, r, ← hsetX, ← hsetY, ZMod.card] using
      hprep
  apply (hc P J D R bin ks kt kb ss st cutoff h C rawSteps prepSteps detectorSteps).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprep' (pow_nonneg hCp 4)))
      le_rfl) (by norm_num : (0 : ℝ) ≤ 64)).trans_eq
  ring

/-- Every actual local dependency of the first normalized pilot is strictly earlier.
No statistical accuracy parameter changes HP.k or the task order. -/
theorem initialPilotNormalized_ranks (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    (HierarchyTask.row (k := HP.k) 0 (.pilotInput ⟨0, HP.k_pos⟩)).rank <
      (HierarchyTask.row 0 (.pilotPreparation ⟨0, HP.k_pos⟩)).rank ∧
    ∀ child ∈ (HierarchyTask.row (k := HP.k) 0
      (.pilotNormalized ⟨0, HP.k_pos⟩)).children,
      child.rank < (HierarchyTask.row 0 (.pilotNormalized ⟨0, HP.k_pos⟩)).rank := by
  constructor
  · apply HierarchyTask.rank_lt_of_mem_children
    simp [HierarchyTask.children, BoundedRowTask.children]
  · intro child hc
    exact HierarchyTask.rank_lt_of_mem_children hc

/-- Allocated root accuracy for the genuine normalized child. Positive RAW/detector
tolerances precede the calls; preparation uses parameter one (two actual graph steps).
Its joint normalizer is paid by RAW perturbation and conditional Jensen, without a
pointwise PREP accuracy premise. The target is the original true normalized request;
identification and payment of its completed outer walk are in `InitialPilotCompleted`. -/
theorem initialPilotNormalized_accuracy
    (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ L Cr Cp Cm Lp : ℝ, 0 ≤ L ∧ 0 ≤ Cr ∧ 0 ≤ Cp ∧ 0 ≤ Cm ∧ 0 ≤ Lp ∧
    ∀ (P J : ℕ) [Fact P.Prime] (D : ZMod P), D ≠ 0 →
    ∀ (R : RoleProfile J) (H : Horizon P) (bin ks kt : ℕ),
    ks ≤ H.maxExponent → kt ≤ H.maxExponent →
    ∀ (ss st : List (ZMod P)) (cutoff h : ℝ → ℝ)
      (C : Matrix (ZMod P) (ZMod P) ℝ),
    (∀ v, cutoff v ≠ 0 → h v = 1) →
    ∀ η : ℝ, 0 < η → (∀ v, v ≤ η → HP.ρ v = 1) →
    2 * (1 + 32 / η) ≤ HP.K →
    (∀ x y, 0 ≤ C x y) → C *ᵥ 1 ≤ 1 →
    (∀ x y, rate kt * cutoff (C x y / rate kt) = C x y) →
    ∀ π : ℝ, 0 < π →
    (∀ y, π ≤ (dens {t : FrameChannel P 4 1 | frameRetains P 4 (side P kt) t
      (CopyPadding.identifier D st y)} : ℝ)) →
    ∀ ε : ℝ, 0 < ε →
    let payment := 64 * ((((Cr / rate kt) ^ 4 + Cp ^ 4 * (Lp / rate kt) ^ 4) *
      (P : ℝ) ^ 2) + Cm ^ 4)
    let tolerance := ε / (1 + payment)
    let detectorPayment := (P : ℝ) * rate kt / (rate ks * π)
    let rawSteps := initialPilotRawSteps HP D R bin ks kt kt ss st cutoff h C tolerance
    let detectorSteps := initialPilotSteps HP L D R bin kt kt kt ss st cutoff h C
      (tolerance / (1 + detectorPayment))
    let r : HierarchyTask.Request HP.k (Fin J) (ZMod P) :=
      ⟨.row 0 (.pilotNormalized ⟨0, HP.k_pos⟩), gridChannel R.source ks ss,
        gridChannel R.terminal kt st, gridChannel R.terminal kt st⟩
    let truePrep := fun σ => correctionPrep (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff
      HP.K HP.incomingCap (rate kt) C (polynomialPrepCutoff4 HP.θ) HP.ρ
      {x | X R.source (side P ks) (CopyPadding.identifier D ss) σ x}
      {y | Y R.terminal (side P kt) (CopyPadding.identifier D st) σ y}
    0 < rawSteps ∧ 0 < detectorSteps ∧
    rootDistPow 4 P (rate ks)
      (X R.source (side P ks) (CopyPadding.identifier D ss))
      (Y R.terminal (side P kt) (CopyPadding.identifier D st))
      (initialPilotNormalized HP D R bin ks kt kt ss st cutoff h C rawSteps 1 detectorSteps)
      (correctionRequest D id r (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff HP.ρ
        HP.toHierarchyParams.atomCutoff HP.γ HP.K HP.incomingCap
        (fun _ => C) truePrep
        (fun _ => PilotRowRecipe.maximum 0 (initialTrueDetector HP D R ks kt ss st C))) ≤
      ε ^ 4 := by
  obtain ⟨L, hL, hd⟩ := initialPilotDetector_accuracy HP
  obtain ⟨Cr, Cp, Cm, Lp, hCr, hCp, hCm, hLp, hc⟩ :=
    initialPilotNormalized_raw_detector_moment HP
  refine ⟨L, Cr, Cp, Cm, Lp, hL, hCr, hCp, hCm, hLp, ?_⟩
  intro P J inst D hD R H bin ks kt hks hkt ss st cutoff h C hkh η hη hρη hK hC hC1
    hcover π hπ hY ε hε payment tolerance detectorPayment rawSteps detectorSteps r truePrep
  have hp0 : 0 ≤ payment := by dsimp only [payment]; positivity
  have ht : 0 < tolerance := div_pos hε (by linarith : 0 < 1 + payment)
  obtain ⟨hrs, hr⟩ := initialPilotRaw_allocated HP D R bin ks kt kt ss st cutoff h C ht
  rw [initialPilotRaw_mean_eq_of_cover HP D hD R H bin ks kt hks hkt ss st cutoff h C
    hkh hη hρη hK hC hC1 hcover] at hr
  obtain ⟨hds, he⟩ := hd P J D hD R H bin ks kt hkt ss st cutoff h C hkh η hη hρη hK
    hC hC1 hcover π hπ hY tolerance ht
  have hb := hc P J D R bin ks kt kt ss st cutoff h C rawSteps 1 detectorSteps
  dsimp only at hb
  obtain ⟨hXiff, hYiff, hsetX, hsetY⟩ := gridChannel_retains_equiv D R ks kt ss st
  have hprep : (fun σ => correctionPrep (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff
      HP.K HP.incomingCap (rate kt) C (polynomialPrepCutoff4 HP.θ) HP.ρ
      {v | r.source.retains (channels D) σ (id v)}
      {v | r.terminal.retains (channels D) σ (id v)}) = truePrep :=
    funext fun σ => by
      dsimp only [truePrep, r]
      rw [hsetX σ, hsetY σ]
  unfold rootDistPow at hb ⊢
  rw [rowNormPow_congr_masks hXiff hYiff, rowNormPow_congr_masks hXiff hYiff,
    rowNormPow_congr_masks hXiff hYiff, hprep] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
      (mul_le_mul_of_nonneg_left he (pow_nonneg hCm 4))) (by norm_num : (0 : ℝ) ≤ 64))
  have hpay : 64 * (((Cr / rate kt) ^ 4 + Cp ^ 4 * (Lp / rate kt) ^ 4) * (P : ℝ) ^ 2 *
      tolerance ^ 4 + Cm ^ 4 * tolerance ^ 4) = payment * tolerance ^ 4 := by
    dsimp only [payment]; ring
  rw [hpay] at hb'
  exact ⟨hrs, hds, hb'.trans (calibrated_fourth_moment hp0 hε)⟩

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

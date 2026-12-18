/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.LevelZero
import CslibFrontier.Computability.Circuit.Frontier.Layouts.CappedCompression
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.OffMedian
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.UnionBound
import CslibFrontier.Foundations.Probability.WeightedSecondMoment
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Depth-one `CappedCompression` symmetric bisection

Given a subset `X ⊆ V` of a finite loopless cubic multigraph `G` in which every vertex has at most
one incident edge in `G.edgeCut X`, the induced subgraph `H = G.induce X` has minimum degree at
least `2` and maximum degree at most `3`. Compressing `H` with vertex weights
`w(x) = 1 + |inc_G(x) ∩ ∂X| ≤ 2` and weight cap `M` to saturation yields a loopless subcubic
quotient multigraph `Q` whose degree-`1`/`2` block count is `O(|V| / M)` and whose degree-`3`
block count satisfies `#Q₃ + |∂X| ≤ |X| + #Q_{1,2}`
(`CappedCompression.card_deg_three_add_le_of_two_le_deg`).

Pairing a symmetric (`t = 0`) Gaussian cut on degree-`3` blocks with independent fair Gaussian
signs on low-degree blocks places every block on each side with probability `1 / 2`. Applying
second-moment concentration (`WeightedSecondMoment`) simultaneously to block vertex weights,
block boundary weights, and degree-`3` straddling counts produces a `BoundedBisection`
`X = X₁ ⊔ X₂` with `|Xᵢ| ≤ |X| / 2 + η |V|` and
`|G.edgeCut Xᵢ| ≤ lyap gaussianCoefficient G X + (δ / 2) |V|`.

## Main results

* `Cslib.Circuits.Frontier.Carving.bisect_compressed_zero`: depth-one symmetric bisection of any
  subset `X` with at most one boundary edge per vertex.

## Implementation notes

The paired product measure `pairedGaussian` and quotient degree-filter finsets `lowDegVertices`
and `degThreeVertices` are named private helpers, eliminating repeated `Measure.pi` terms and
`let`-bindings in intermediate lemma statements. All quotient compression machinery stays private
behind the single public bisection endpoint `bisect_compressed_zero`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

open SimpleGraph (closedBall)

namespace Cslib.Circuits.Frontier.Carving

open Cslib.Circuits.Frontier.Gaussian Cslib.Circuits.Frontier.Multigraph

/-! ### Paired Gaussian events on a subcubic quotient multigraph -/

section PairedGaussian

variable {β ε : Type*}

/-- Product of independent pairs of standard Gaussian coordinates indexed by `β`. -/
private noncomputable abbrev pairedGaussian (β : Type*) [Fintype β] : Measure (β → ℝ × ℝ) :=
  Measure.pi fun _ : β => (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- First-coordinate projection of a paired Gaussian sample. -/
private abbrev fstProj (ω : β → ℝ × ℝ) : β → ℝ :=
  fun B => (ω B).1

/-- Projecting each block coordinate `(g, h) ↦ g` preserves the product Gaussian law. -/
private theorem measurePreserving_fstProj [Fintype β] :
    MeasurePreserving (fstProj (β := β)) (pairedGaussian β)
      (Measure.pi fun _ : β => gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 := Measure.pi_map_pi
    (μ := fun _ : β => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun _ (z : ℝ × ℝ) => z.1) fun _ => measurable_fst.aemeasurable
  simpa [fstProj, pairedGaussian, Measure.fst_prod] using h1

/-- Vertices of `Q` having degree `1` or `2`. -/
private noncomputable def lowDegVertices [Fintype β] (Q : Multigraph β ε) : Finset β :=
  open Classical in
  Finset.univ.filter fun B : β => 1 ≤ (Q.incidenceSet B).ncard ∧ (Q.incidenceSet B).ncard ≤ 2

/-- Vertices of `Q` having degree `3`. -/
private noncomputable def degThreeVertices [Fintype β] (Q : Multigraph β ε) : Finset β :=
  open Classical in
  Finset.univ.filter fun B : β => (Q.incidenceSet B).ncard = 3

/-- Symmetric (`t = 0`) side event on a subcubic multigraph `Q`: degree-`3` vertices follow the
Gaussian `lowSide` score using the first coordinate, while lower-degree vertices use an independent
fair sign `(ω B).2 < 0`. -/
private noncomputable def blockSideEvent [Fintype β] [Finite ε] (Q : Multigraph β ε)
    (q : ℝ) (R : ℕ) (B : β) : Set (β → ℝ × ℝ) :=
  if (Q.incidenceSet B).ncard = 3 then
    {ω | B ∈ lowSide Q (edgeScore Q q R (fstProj ω)) 0}
  else
    {ω | (ω B).2 < 0}

/-- Measurability of `blockSideEvent`. -/
private theorem measurableSet_blockSideEvent [Fintype β] [Finite ε]
    (Q : Multigraph β ε) (q : ℝ) (R : ℕ) (B : β) :
    MeasurableSet (blockSideEvent Q q R B) := by
  dsimp only [blockSideEvent]
  split_ifs
  · exact (measurableSet_lowSide Q q R 0 B).preimage (by fun_prop)
  · exact measurableSet_lt (measurable_snd.comp (measurable_pi_apply B)) measurable_const

/-- Locality of `blockSideEvent`: depends only on coordinates inside `closedBall _ B (R + 1)`. -/
private theorem dependsOn_blockSideEvent [Fintype β] [Finite ε] (Q : Multigraph β ε)
    (q : ℝ) (R : ℕ) (B : β) :
    DependsOn (· ∈ blockSideEvent Q q R B) (closedBall Q.toSimpleGraph B (R + 1)) := by
  intro ω₁ ω₂ hω
  dsimp only [blockSideEvent]
  split_ifs
  · exact dependsOn_lowSide Q q R 0 B fun z hz => congrArg Prod.fst (hω z hz)
  · have hB_mem : B ∈ closedBall Q.toSimpleGraph B (R + 1) := by simp [closedBall]
    simp [congrArg Prod.snd (hω B hB_mem)]

/-- Every vertex `B` of a loopless subcubic multigraph enters `blockSideEvent` with probability
`1 / 2`. -/
private theorem measureReal_blockSideEvent_eq_half [Fintype β] [Finite ε]
    {Q : Multigraph β ε} (hloop : Q.Loopless) (hdeg : Q.MaxDegreeLE 3) {q : ℝ} (hq : 0 ≤ q)
    {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) (B : β) :
    (pairedGaussian β).real (blockSideEvent Q q R B) = 1 / 2 := by
  dsimp only [blockSideEvent]
  split_ifs with hdegB
  · have hpre : {ω : β → ℝ × ℝ | B ∈ lowSide Q (edgeScore Q q R (fstProj ω)) 0} =
        fstProj ⁻¹' {ω' | B ∈ lowSide Q (edgeScore Q q R ω') 0} := rfl
    rw [hpre, measurePreserving_fstProj.measureReal_preimage
      (measurableSet_lowSide Q q R 0 B).nullMeasurableSet]
    exact measureReal_lowSide_zero_eq_half hloop hdeg hq (by linarith) hρ hdegB
  · have hsnd : MeasurePreserving Prod.snd ((gaussianReal 0 1).prod (gaussianReal 0 1))
        (gaussianReal 0 1) := ⟨measurable_snd, Measure.snd_prod⟩
    have hproj_mp := hsnd.comp
      (measurePreserving_eval (fun _ : β => (gaussianReal 0 1).prod (gaussianReal 0 1)) B)
    have hpre : {ω : β → ℝ × ℝ | (ω B).2 < 0} =
        (Prod.snd ∘ Function.eval B) ⁻¹' Iio 0 := rfl
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [hpre, hproj_mp.measureReal_preimage measurableSet_Iio.nullMeasurableSet,
      measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, cdf_gaussianReal_zero_zero one_ne_zero]
    norm_num

/-- Straddling event on degree-`3` vertices of a subcubic multigraph under the paired Gaussian
sample (empty on vertices of degree `< 3`). -/
private noncomputable def blockStradEvent [Fintype β] (Q : Multigraph β ε)
    (q : ℝ) (R : ℕ) (B : β) : Set (β → ℝ × ℝ) :=
  if (Q.incidenceSet B).ncard = 3 then
    fstProj ⁻¹' straddleEvent Q q R 0 B
  else
    ∅

/-- Measurability of `blockStradEvent`. -/
private theorem measurableSet_blockStradEvent [Fintype β] [Finite ε]
    (Q : Multigraph β ε) (q : ℝ) (R : ℕ) (B : β) :
    MeasurableSet (blockStradEvent Q q R B) := by
  dsimp only [blockStradEvent]
  split_ifs
  · exact (measurableSet_straddleEvent 0 B (q := q) (R := R)).preimage (by fun_prop)
  · exact MeasurableSet.empty

/-- Locality of `blockStradEvent`: depends only on coordinates inside `closedBall _ B (R + 1)`. -/
private theorem dependsOn_blockStradEvent [Fintype β] (Q : Multigraph β ε)
    (q : ℝ) (R : ℕ) (B : β) :
    DependsOn (· ∈ blockStradEvent Q q R B) (closedBall Q.toSimpleGraph B (R + 1)) := by
  intro ω₁ ω₂ hω
  dsimp only [blockStradEvent]
  split_ifs
  · exact dependsOn_straddleEvent q R 0 B fun z hz => congrArg Prod.fst (hω z hz)
  · rfl

/-- Single-vertex straddle probability bound for `blockStradEvent`. -/
private theorem measureReal_blockStradEvent_le [Fintype β] [Finite ε]
    {Q : Multigraph β ε} (hloop : Q.Loopless) (hdeg : Q.MaxDegreeLE 3) {q : ℝ} (hq : 0 ≤ q)
    {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) (B : β) :
    (pairedGaussian β).real (blockStradEvent Q q R B) ≤
      if (Q.incidenceSet B).ncard = 3 then straddleBound ρ₀ else 0 := by
  dsimp only [blockStradEvent]
  split_ifs with hdegB
  · rw [measurePreserving_fstProj.measureReal_preimage
      (measurableSet_straddleEvent q R 0 B).nullMeasurableSet]
    have hb := measureReal_straddleEvent_le_of_ncard_eq_three hloop hdeg hq hρ₀ hρ 0 hdegB
    simpa using hb
  · simp

/-- Cut bound on `blockSideEvent`: cut edges of `S_Q = {B | ω ∈ blockSideEvent Q q R B}` either
touch a block of degree `1` or `2` (at most `2` each) or join two degree-`3` blocks (injected into
`blockStradEvent`). -/
private theorem ncard_edgeCut_blockSideEvent_le [Fintype β] [Finite ε]
    {Q : Multigraph β ε} (hdeg : Q.MaxDegreeLE 3) (q : ℝ) (R : ℕ) (ω : β → ℝ × ℝ) :
    (Q.edgeCut {B | ω ∈ blockSideEvent Q q R B}).ncard ≤
      2 * (lowDegVertices Q).card + {B : β | ω ∈ blockStradEvent Q q R B}.ncard := by
  classical
  have := Fintype.ofFinite ε
  set S_Q : Set β := {B | ω ∈ blockSideEvent Q q R B}
  set Lset := lowDegVertices Q
  set E_low := {e ∈ Q.edgeCut S_Q | Q.src e ∈ Lset ∨ Q.tgt e ∈ Lset}
  set E_33 := {e ∈ Q.edgeCut S_Q | (Q.incidenceSet (Q.src e)).ncard = 3 ∧
    (Q.incidenceSet (Q.tgt e)).ncard = 3}
  -- Split `Q.edgeCut S_Q` into edges touching a low-degree block and edges between degree-`3`
  -- blocks.
  have hcover : Q.edgeCut S_Q ⊆ E_low ∪ E_33 := by
    intro e he
    have hs0 : 1 ≤ (Q.incidenceSet (Q.src e)).ncard := (ncard_pos (toFinite _)).mpr ⟨e, Or.inl rfl⟩
    have ht0 : 1 ≤ (Q.incidenceSet (Q.tgt e)).ncard := (ncard_pos (toFinite _)).mpr ⟨e, Or.inr rfl⟩
    have hs3 := hdeg (Q.src e)
    have ht3 := hdeg (Q.tgt e)
    by_cases hsL : (Q.incidenceSet (Q.src e)).ncard ≤ 2
    · exact Or.inl ⟨he, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0, hsL⟩)⟩
    by_cases htL : (Q.incidenceSet (Q.tgt e)).ncard ≤ 2
    · exact Or.inl ⟨he, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0, htL⟩)⟩
    · exact Or.inr ⟨he, by omega, by omega⟩
  have hlow_bound : E_low.ncard ≤ 2 * Lset.card := by
    have hsub : E_low ⊆ ↑(Lset.biUnion fun B => (Q.incidenceSet B).toFinset) := by
      rintro e ⟨-, hs | ht⟩
      · exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨Q.src e, hs,
          Set.mem_toFinset.mpr (Or.inl rfl)⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨Q.tgt e, ht,
          Set.mem_toFinset.mpr (Or.inr rfl)⟩)
    refine (ncard_le_ncard hsub (toFinite _)).trans ?_
    rw [ncard_coe_finset]
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ B ∈ Lset, (Q.incidenceSet B).toFinset.card
        ≤ ∑ _B ∈ Lset, 2 := Finset.sum_le_sum fun B hB => by
          rw [← Set.ncard_eq_toFinset_card']
          obtain ⟨_, _, hle2⟩ := Finset.mem_filter.mp hB
          exact hle2
      _ = 2 * Lset.card := by simp [Nat.mul_comm]
  have h33_bound : E_33.ncard ≤ {B : β | ω ∈ blockStradEvent Q q R B}.ncard := by
    set D3 : Set β := {B | (Q.incidenceSet B).ncard = 3}
    have hcut := ncard_edgeCut_inter_le_straddling (G := Q) (D := D3) (S := S_Q)
      (fun _ h => h) (edgeScore Q q R (fstProj ω)) 0 fun B hB => by
        simp only [D3, mem_ofPred_eq] at hB
        simp [S_Q, blockSideEvent, hB]
    refine hcut.trans (ncard_le_ncard ?_ (toFinite _))
    rintro B ⟨hB, hstrad⟩
    simp only [D3, mem_ofPred_eq] at hB
    simpa [blockStradEvent, hB, straddleEvent] using hstrad
  exact ((ncard_le_ncard hcover (toFinite _)).trans (ncard_union_le _ _)).trans
    (Nat.add_le_add hlow_bound h33_bound)

/-- Simultaneous second-moment concentration on `Q` for two bounded vertex-weight functions `vWt`
and `bWt` on `blockSideEvent` and the unweighted count of `blockStradEvent`. -/
private theorem exists_concentrated_blockSample [Fintype β] [Finite ε]
    {Q : Multigraph β ε} (hdeg : Q.MaxDegreeLE 3) (q : ℝ) (R : ℕ)
    {M : ℕ} (hM1 : (1 : ℝ) ≤ M) {h η : ℝ} (hη : 0 < η) (hcard : (Fintype.card β : ℝ) ≤ h)
    (large : 4 * (M : ℝ) ^ 2 * (vertexOverlap 3 R : ℝ) / η ^ 2 < h)
    {vWt bWt : β → ℝ} (hvWt_nonneg : ∀ B, 0 ≤ vWt B) (hvWt_le : ∀ B, vWt B ≤ M)
    (hbWt_nonneg : ∀ B, 0 ≤ bWt B) (hbWt_le : ∀ B, bWt B ≤ M) :
    ∃ ω : β → ℝ × ℝ,
      ω ∉ weightedDeviation (pairedGaussian β) Finset.univ vWt (blockSideEvent Q q R) (η * h) ∧
      ω ∉ weightedDeviation (pairedGaussian β) Finset.univ bWt (blockSideEvent Q q R) (η * h) ∧
      ω ∉ weightedDeviation (pairedGaussian β) Finset.univ 1 (blockStradEvent Q q R) (η * h) := by
  set c : ℝ := η * h
  set D := vertexOverlap 3 R
  have hh_pos : 0 < h := lt_of_le_of_lt (by positivity) large
  have hdev (w : β → ℝ) {A : β → Set (β → ℝ × ℝ)} (hA : ∀ B, MeasurableSet (A B))
      (hAd : ∀ B, DependsOn (· ∈ A B) (closedBall Q.toSimpleGraph B (R + 1)))
      (hw0 : ∀ B, 0 ≤ w B) (hwM : ∀ B, w B ≤ M) :
      (pairedGaussian β).real (weightedDeviation (pairedGaussian β) Finset.univ w A c) ≤
        h * M ^ 2 * D / c ^ 2 := by
    refine (measureReal_weightedDeviation_le _ (fun B _ => hA B) (fun B _ => hw0 B)
      (fun B _ => hwM B) _ (fun B _ => hAd B)
      (fun B _ => card_not_disjoint_closedBall_le hdeg (by norm_num) R B)
      (by positivity)).trans ?_
    gcongr
    simpa using hcard
  have hdevV := hdev vWt (measurableSet_blockSideEvent Q q R) (dependsOn_blockSideEvent Q q R)
    hvWt_nonneg hvWt_le
  have hdevB := hdev bWt (measurableSet_blockSideEvent Q q R) (dependsOn_blockSideEvent Q q R)
    hbWt_nonneg hbWt_le
  have hdevS := hdev 1 (measurableSet_blockStradEvent Q q R) (dependsOn_blockStradEvent Q q R)
    (fun _ => zero_le_one) (fun _ => hM1)
  have h34 : 3 * (M : ℝ) ^ 2 * D / η ^ 2 ≤ 4 * (M : ℝ) ^ 2 * D / η ^ 2 := by
    gcongr
    norm_num
  obtain ⟨ω, hω⟩ := exists_notMem_of_measureReal_lt_one (((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hdevV hdevB)) hdevS)).trans_lt
    (by
      calc _ = 3 * (M : ℝ) ^ 2 * D * h / c ^ 2 := by ring
        _ < 1 := mul_div_mul_sq_lt_one hη.ne' hh_pos (h34.trans_lt large)))
  simp only [mem_union, not_or] at hω
  obtain ⟨⟨hωV, hωB⟩, hωS⟩ := hω
  exact ⟨ω, hωV, hωB, hωS⟩

/-- Extract the upper bound on `{B | ω ∈ blockStradEvent Q q R B}.ncard` from non-membership in the
unweighted `weightedDeviation` bad event. -/
private theorem ncard_blockStradEvent_le [Fintype β] [Finite ε]
    {Q : Multigraph β ε} (hloop : Q.Loopless) (hdeg : Q.MaxDegreeLE 3) {q : ℝ} (hq : 0 ≤ q)
    {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) {c : ℝ} {ω : β → ℝ × ℝ}
    (hω : ω ∉ weightedDeviation (pairedGaussian β) Finset.univ 1 (blockStradEvent Q q R) c) :
    ({B : β | ω ∈ blockStradEvent Q q R B}.ncard : ℝ) ≤
      ((degThreeVertices Q).card : ℝ) * straddleBound ρ₀ + c := by
  classical
  simp only [weightedDeviation, mem_ofPred_eq, not_le, Pi.one_apply, one_mul] at hω
  have hmean_le : ∑ B : β, (pairedGaussian β).real (blockStradEvent Q q R B) ≤
      ((degThreeVertices Q).card : ℝ) * straddleBound ρ₀ := by
    calc ∑ B : β, (pairedGaussian β).real (blockStradEvent Q q R B)
        ≤ ∑ B : β, if (Q.incidenceSet B).ncard = 3 then straddleBound ρ₀ else 0 :=
          Finset.sum_le_sum fun B _ => measureReal_blockStradEvent_le hloop hdeg hq hρ₀ hρ B
      _ = ((degThreeVertices Q).card : ℝ) * straddleBound ρ₀ := by
          rw [degThreeVertices, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul]
  rw [← ncard_eq_sum_indicator] at hω
  linarith only [(abs_lt.mp hω).2, hmean_le]

end PairedGaussian

/-! ### Saturated compression counts and lifted block weights -/

section SaturatedWeights

variable {V E : Type*}

/-- Pointwise degree split at each vertex `x : X` in a cubic multigraph: induced degree plus
incident boundary-edge count equals `3`. -/
private theorem ncard_induce_incidenceSet_add [Finite E] {G : Multigraph V E}
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (X : Set V) (x : X) :
    ((G.induce X).incidenceSet x).ncard + (G.incidenceSet x.val ∩ G.edgeCut X).ncard = 3 := by
  classical
  set A := Subtype.val '' (G.induce X).incidenceSet x
  set B := G.incidenceSet x.val ∩ G.edgeCut X
  have hdisj : Disjoint A B := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨e, hs, ht⟩, -, rfl⟩ ⟨-, hcut⟩
    exact hcut (iff_of_true hs ht)
  have hunion : A ∪ B = G.incidenceSet x.val := by
    ext e
    constructor
    · rintro (⟨⟨e, hs, ht⟩, hx, rfl⟩ | ⟨hx, -⟩)
      · rcases hx with hsx | htx
        · exact Or.inl (congrArg Subtype.val hsx)
        · exact Or.inr (congrArg Subtype.val htx)
      · exact hx
    · intro hx
      by_cases hcut : e ∈ G.edgeCut X
      · exact Or.inr ⟨hx, hcut⟩
      · rw [mem_edgeCut, not_not] at hcut
        rcases hx with heq | heq
        · have hs : G.src e ∈ X := heq ▸ x.property
          exact Or.inl ⟨⟨e, hs, hcut.mp hs⟩, Or.inl (Subtype.ext heq), rfl⟩
        · have ht : G.tgt e ∈ X := heq ▸ x.property
          exact Or.inl ⟨⟨e, hcut.mpr ht, ht⟩, Or.inr (Subtype.ext heq), rfl⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, ← ncard_union_eq hdisj, hunion, h3 x.val]

/-- Handshaking identity on `G.induce X` inside a loopless cubic multigraph:
`2 |E(G.induce X)| + |G.edgeCut X| = 3 |X|`. -/
private theorem two_mul_card_induce_edges_add_edgeCut [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (X : Set V) [Finite X] :
    2 * Nat.card {e : E // G.src e ∈ X ∧ G.tgt e ∈ X} + (G.edgeCut X).ncard = 3 * Nat.card X := by
  have := Fintype.ofFinite X
  have hloop_ind : (G.induce X).Loopless := fun e h => hloop e.val (congrArg Subtype.val h)
  have hind_sum := (G.induce X).sum_ncard_incidenceSet hloop_ind
  have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset X)) rfl
    fun x _ => ncard_induce_incidenceSet_add h3 X x
  rw [Finset.sum_add_distrib, hind_sum, sum_ncard_incidence_edgeCut, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card (α := X)] at htot
  omega

/-- Upper bound on the number of degree-`1` and degree-`2` blocks in a saturated weight-capped
compression of `G.induce X`. -/
private theorem card_lowDegVertices_le [Finite V] [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {X : Set V} [Fintype X]
    (hH_cut_sum : ∑ x : X, (G.incidenceSet x.val ∩ G.edgeCut X).ncard = (G.edgeCut X).ncard)
    {M : ℕ} (hM : 0 < M)
    {cmp : CappedCompression (G.induce X)
      (fun x : X => 1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard) 3 M}
    (hsat : cmp.Saturated) :
    ((lowDegVertices cmp.quotient).card : ℝ) ≤ 32 / (M : ℝ) * (Nat.card V : ℝ) := by
  classical
  have := Fintype.ofFinite E
  have hcard_X : Nat.card X = X.ncard := Nat.card_coe_set_eq X
  have hsum_w_le : ∑ x : X, (1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard) ≤ 4 * Nat.card V := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, hcard_X, hH_cut_sum]
    have hE := two_mul_card_edges_eq_cubic hloop h3
    have hcut_le : (G.edgeCut X).ncard ≤ Nat.card E := ncard_le_card _
    have hX_le : X.ncard ≤ Nat.card V := ncard_le_card X
    omega
  have hsat_bound := hsat.mul_card_deg_one_two_le
  rw [lowDegVertices, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hM)]
  exact_mod_cast (by linarith : _ * M ≤ 32 * Nat.card V)

/-- Degree-`3` block count bound for a weight-capped compression of `G.induce X` when `G.induce X`
has minimum degree at least `2`. -/
private theorem card_degThreeVertices_add_edgeCut_le [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) {X : Set V} [Finite X]
    (hH_min : ∀ x : X, 2 ≤ ((G.induce X).incidenceSet x).ncard)
    (hH_hand : 2 * Nat.card {e : E // G.src e ∈ X ∧ G.tgt e ∈ X} + (G.edgeCut X).ncard =
      3 * Nat.card X)
    {M : ℕ}
    (cmp : CappedCompression (G.induce X)
      (fun x : X => 1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard) 3 M) :
    ((degThreeVertices cmp.quotient).card : ℝ) + ((G.edgeCut X).ncard : ℝ) ≤
      (X.ncard : ℝ) + ((lowDegVertices cmp.quotient).card : ℝ) := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite X
  have hH_loop : (G.induce X).Loopless := fun e he => hloop e.val (congrArg Subtype.val he)
  have hdeg3 := cmp.card_deg_three_add_le_of_two_le_deg hH_loop hH_min hH_hand
  have hQ1_sub : (Finset.univ.filter fun B : cmp.blocks =>
      (cmp.quotient.incidenceSet B).ncard = 1).card ≤ (lowDegVertices cmp.quotient).card :=
    Finset.card_le_card fun B hB => by
      simp only [lowDegVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      omega
  rw [Nat.card_coe_set_eq X] at hdeg3
  rw [degThreeVertices]
  exact_mod_cast (by omega :
    (Finset.univ.filter fun B : cmp.blocks =>
      (cmp.quotient.incidenceSet B).ncard = 3).card + (G.edgeCut X).ncard ≤
    X.ncard + (lowDegVertices cmp.quotient).card)

/-- Number of vertices in a compression block `B`, as a real weight. -/
private noncomputable def blockVertexWeight {G : Multigraph V E} {X : Set V}
    [Fintype X] {w : X → ℕ} {d M : ℕ} (cmp : CappedCompression (G.induce X) w d M)
    (B : cmp.blocks) : ℝ :=
  open Classical in
  ((Finset.univ.filter fun x : X => cmp.blockOf x = B).card : ℝ)

/-- Number of `G.edgeCut X` boundary edges incident to a compression block `B`, as a real
weight. -/
private noncomputable def blockCutWeight {G : Multigraph V E} {X : Set V}
    [Fintype X] {w : X → ℕ} {d M : ℕ} (cmp : CappedCompression (G.induce X) w d M)
    (B : cmp.blocks) : ℝ :=
  open Classical in
  ((∑ x ∈ Finset.univ.filter (fun x : X => cmp.blockOf x = B),
    (G.incidenceSet x.val ∩ G.edgeCut X).ncard : ℕ) : ℝ)

private theorem blockVertexWeight_nonneg {G : Multigraph V E} {X : Set V} [Fintype X]
    {w : X → ℕ} {d M : ℕ} (cmp : CappedCompression (G.induce X) w d M) (B : cmp.blocks) :
    0 ≤ blockVertexWeight cmp B :=
  Nat.cast_nonneg _

private theorem blockVertexWeight_le {G : Multigraph V E} {X : Set V} [Fintype X] {M : ℕ}
    (cmp : CappedCompression (G.induce X)
      (fun x : X => 1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard) 3 M) (B : cmp.blocks) :
    blockVertexWeight cmp B ≤ M := by
  classical
  have hcard_eq :
      (Finset.univ.filter fun x : X => cmp.blockOf x = B).card = ({x : X | x ∈ B.val}).ncard := by
    rw [← ncard_coe_finset]
    congr 1
    ext x
    simp [cmp.mem_iff_blockOf_eq]
  refine Nat.cast_le.mpr (le_trans ?_ (cmp.blockWeight_le B))
  rw [hcard_eq, cmp.ncard_block_eq_length B, CappedCompression.blockWeight]
  simpa only [Nat.cast_id, mul_one] using
    List.length_mul_le_sum_map (c := 1) fun (_ : X) _ => Nat.le_add_right _ _

private theorem sum_blockVertexWeight {G : Multigraph V E} {X : Set V} [Fintype X]
    {w : X → ℕ} {d M : ℕ} (cmp : CappedCompression (G.induce X) w d M) :
    ∑ B : cmp.blocks, blockVertexWeight cmp B = (X.ncard : ℝ) := by
  classical
  simp only [blockVertexWeight]
  rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private theorem blockCutWeight_nonneg {G : Multigraph V E} {X : Set V} [Fintype X]
    {w : X → ℕ} {d M : ℕ} (cmp : CappedCompression (G.induce X) w d M) (B : cmp.blocks) :
    0 ≤ blockCutWeight cmp B :=
  Nat.cast_nonneg _

private theorem blockCutWeight_le {G : Multigraph V E} {X : Set V} [Fintype X] {M : ℕ}
    (cmp : CappedCompression (G.induce X)
      (fun x : X => 1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard) 3 M) (B : cmp.blocks) :
    blockCutWeight cmp B ≤ M := by
  classical
  have hfin : B.val.toFinset = Finset.univ.filter (fun x : X => cmp.blockOf x = B) := by
    ext x
    simp [cmp.mem_iff_blockOf_eq]
  have hle : (∑ x ∈ Finset.univ.filter (fun x : X => cmp.blockOf x = B),
      (G.incidenceSet x.val ∩ G.edgeCut X).ncard) ≤ cmp.blockWeight B := by
    rw [CappedCompression.blockWeight, ← List.sum_toFinset _ (cmp.nodup B.val B.property), hfin]
    exact Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _
  exact Nat.cast_le.mpr (hle.trans (cmp.blockWeight_le B))

private theorem sum_blockCutWeight {G : Multigraph V E} {X : Set V} [Fintype X]
    {w : X → ℕ} {d M : ℕ} (cmp : CappedCompression (G.induce X) w d M)
    (hcut_sum : ∑ x : X, (G.incidenceSet x.val ∩ G.edgeCut X).ncard = (G.edgeCut X).ncard) :
    ∑ B : cmp.blocks, blockCutWeight cmp B = ((G.edgeCut X).ncard : ℝ) := by
  classical
  simp only [blockCutWeight]
  rw [← Nat.cast_sum, Finset.sum_fiberwise, hcut_sum]

/-- Vertex count of the lift `Subtype.val '' (cmp.blockOf ⁻¹' {B | ω ∈ A B})` as an
indicator-weighted sum of `blockVertexWeight`. -/
private theorem ncard_lifted_eq_sum_vertexWeight {Ω : Type*} {G : Multigraph V E}
    {X : Set V} [Fintype X] {w : X → ℕ} {d M : ℕ}
    (cmp : CappedCompression (G.induce X) w d M) (A : cmp.blocks → Set Ω) (ω : Ω) :
    ((Subtype.val '' (cmp.blockOf ⁻¹' {B : cmp.blocks | ω ∈ A B})).ncard : ℝ) =
      ∑ B : cmp.blocks, blockVertexWeight cmp B * (A B).indicator 1 ω := by
  classical
  set S : Set cmp.blocks := {B | ω ∈ A B}
  rw [ncard_image_of_injective _ Subtype.val_injective]
  have hpre_fin : (cmp.blockOf ⁻¹' S).ncard =
      ∑ B ∈ Finset.univ.filter (· ∈ S),
        (Finset.univ.filter fun x : X => cmp.blockOf x = B).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter, ← ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [hpre_fin]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  dsimp [blockVertexWeight]
  by_cases hB : ω ∈ A B <;> simp [S, hB]

/-- Boundary-edge count `{e ∈ ∂X | endIn G X e ∈ X₁}` for a lifted block set `X₁` as an
indicator-weighted sum of `blockCutWeight`. -/
private theorem ncard_endIn_lifted_eq_sum_cutWeight {Ω : Type*} [Finite E]
    {G : Multigraph V E} {X : Set V} [Fintype X] {w : X → ℕ} {d M : ℕ}
    (cmp : CappedCompression (G.induce X) w d M) (A : cmp.blocks → Set Ω) (ω : Ω) :
    ({e ∈ G.edgeCut X | endIn G X e ∈
        Subtype.val '' (cmp.blockOf ⁻¹' {B : cmp.blocks | ω ∈ A B})}.ncard : ℝ) =
      ∑ B : cmp.blocks, blockCutWeight cmp B * (A B).indicator 1 ω := by
  classical
  have := Fintype.ofFinite E
  set S : Set cmp.blocks := {B | ω ∈ A B}
  -- Partition the boundary edges landing in the lift by their unique endpoint in `X`.
  have hpart_cut : {e ∈ G.edgeCut X | endIn G X e ∈ Subtype.val '' (cmp.blockOf ⁻¹' S)}.ncard =
      ∑ x ∈ Finset.univ.filter (fun x : X => cmp.blockOf x ∈ S),
        (G.incidenceSet x.val ∩ G.edgeCut X).ncard := by
    have h1 (x : X) : (G.incidenceSet x.val ∩ G.edgeCut X).ncard =
        (Finset.univ.filter fun e : E => e ∈ G.incidenceSet x.val ∧ e ∈ G.edgeCut X).card := by
      rw [← ncard_coe_finset]
      congr 1
      ext e
      simp
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · rw [← ncard_coe_finset]
      congr 1
      ext e
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_ofPred_eq]
      constructor
      · rintro ⟨heCut, x, hxS, heqx⟩
        have hm := endIn_mem heCut
        have hinc := mem_incidenceSet_endIn G X e
        have hxeq : x = ⟨endIn G X e, hm⟩ := Subtype.ext heqx
        subst hxeq
        exact ⟨⟨endIn G X e, hm⟩, hxS, hinc, heCut⟩
      · rintro ⟨x, hxS, hinc, heCut⟩
        exact ⟨heCut, x, hxS, eq_endIn heCut x.property hinc⟩
    · intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun e h1' h2' => hne ?_
      obtain ⟨hi1, hc1⟩ := (Finset.mem_filter.mp h1').2
      obtain ⟨hi2, _⟩ := (Finset.mem_filter.mp h2').2
      exact Subtype.ext
        ((eq_endIn hc1 x₁.property hi1).trans (eq_endIn hc1 x₂.property hi2).symm)
  -- Group the vertex sum fiberwise over compression blocks.
  rw [hpart_cut]
  have hgrp : (Finset.univ.filter fun x : X => cmp.blockOf x ∈ S) =
      {x ∈ (Finset.univ : Finset X) | cmp.blockOf x ∈ Finset.univ.filter (· ∈ S)} := by
    ext x
    simp
  rw [hgrp, ← Finset.sum_fiberwise_eq_sum_filter]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  dsimp [blockCutWeight]
  by_cases hB : ω ∈ A B <;> simp [S, hB]

/-- Internal edge-cut size in `G.induce X` of a lifted block set `Subtype.val ''` matches the
quotient edge cut `(cmp.quotient.edgeCut S).ncard`. -/
private theorem ncard_edgeCut_lifted_eq {G : Multigraph V E}
    {X : Set V} {w : X → ℕ} {d M : ℕ}
    (cmp : CappedCompression (G.induce X) w d M) (S : Set cmp.blocks) :
    ((G.induce X).edgeCut {x : X | x.val ∈ Subtype.val '' (cmp.blockOf ⁻¹' S)}).ncard =
      (cmp.quotient.edgeCut S).ncard := by
  have hset : {x : X | x.val ∈ Subtype.val '' (cmp.blockOf ⁻¹' S)} = cmp.blockOf ⁻¹' S := by
    ext x
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨x', hx', heq⟩
    rwa [← Subtype.ext heq]
  rw [hset, cmp.ncard_edgeCut_preimage]

end SaturatedWeights

/-! ### Depth-one bisection inequality and assembly -/

section Bisection

/-- Algebraic reduction bounding the real quotient cut against `lyap gaussianCoefficient G X` minus
the half-boundary share and slack `η * h`. -/
private theorem quotient_cut_add_slack_le_lyap {qCut lCard q3Card xCard cutX sBound δ M η h : ℝ}
    (hδ : 0 < δ) (hh_pos : 0 < h) (hM_pos : 0 < M) (hM_real : 768 / δ ≤ M) (hηδ : η ≤ δ / 16)
    (hstrad : sBound ≤ gaussianCoefficient + δ / 8)
    (hL_nonneg : 0 ≤ lCard) (hq3_nonneg : 0 ≤ q3Card) (hq3_le_h : q3Card ≤ h)
    (hL_le : lCard ≤ 32 / M * h) (hq3_le : q3Card + cutX ≤ xCard + lCard)
    (hqCut : qCut ≤ 2 * lCard + (q3Card * sBound + η * h)) :
    qCut + (1 / 2 * cutX + η * h) ≤
      gaussianCoefficient * xCard + (1 / 2 - gaussianCoefficient) * cutX + δ / 2 * h := by
  have hp_pos := gaussianCoefficient_pos
  have hp_lt1 : gaussianCoefficient ≤ 1 :=
    gaussianCoefficient_lt_three_twentieths.le.trans (by norm_num)
  have hprod : q3Card * sBound ≤ q3Card * gaussianCoefficient + δ / 8 * h := by
    linarith only [mul_le_mul_of_nonneg_left hstrad hq3_nonneg,
      mul_le_mul_of_nonneg_right hq3_le_h (by positivity : (0 : ℝ) ≤ δ / 8)]
  have hq3_p : q3Card * gaussianCoefficient ≤ (xCard - cutX) * gaussianCoefficient + lCard := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith only [hq3_le] : q3Card ≤ xCard - cutX + lCard) hp_pos.le
    have hL1 : lCard * gaussianCoefficient ≤ lCard := mul_le_of_le_one_right hL_nonneg hp_lt1
    linarith only [hmul, hL1]
  have h32 : 3 * (32 / M) ≤ δ / 8 := by
    rw [mul_div_assoc', div_le_iff₀ hM_pos]
    have hm := mul_le_mul_of_nonneg_left hM_real hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at hm
    linarith only [hm]
  have hslack : (δ / 8 + 3 * (32 / M) + 2 * η) * h ≤ δ / 2 * h :=
    mul_le_mul_of_nonneg_right (by linarith only [h32, hηδ, hδ]) hh_pos.le
  linarith only [hqCut, hprod, hq3_p, hL_le, hslack]

/-- **Depth-one `CappedCompression` bisection.** For a subset `X ⊆ V` of a loopless cubic
multigraph `G` where every vertex in `X` has at most one incident edge in `G.edgeCut X`, a
weight-capped compression of `G.induce X` followed by a symmetric (`t = 0`) Gaussian cut produces
a `BoundedBisection` `X = X₁ ⊔ X₂` with `|Xᵢ| ≤ |X| / 2 + η |V|` and
`|G.edgeCut Xᵢ| ≤ lyap gaussianCoefficient G X + (δ / 2) |V|`. -/
theorem bisect_compressed_zero {V E : Type*} [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {q : ℝ} (hq : 0 ≤ q) {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    {δ : ℝ} (hδ : 0 < δ) (hstrad : straddleBound ρ₀ ≤ gaussianCoefficient + δ / 8)
    {M : ℕ} (hM2 : 2 ≤ M) (hM_real : 768 / δ ≤ (M : ℝ))
    {η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ / 16)
    (large : 4 * (M : ℝ) ^ 2 * (vertexOverlap 3 R : ℝ) / η ^ 2 < Nat.card V)
    (X : Set V) (hminX : ∀ v ∈ X, (G.incidenceSet v ∩ G.edgeCut X).ncard ≤ 1) :
    ∃ X₁ X₂ : Set V, BoundedBisection G X
      (1 / 2 * (X.ncard : ℝ) + η * Nat.card V)
      (lyap gaussianCoefficient G X + δ / 2 * Nat.card V) X₁ X₂ := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  have := Fintype.ofFinite X
  set h : ℝ := (Nat.card V : ℝ)
  have hh_pos : 0 < h := lt_of_le_of_lt (by positivity) large
  -- Compress `G.induce X` to saturation with weights `w x = 1 + |inc_G(x) ∩ ∂X|`.
  set H := G.induce X
  have hH_deg (x : X) :
      (H.incidenceSet x).ncard + (G.incidenceSet x.val ∩ G.edgeCut X).ncard = 3 :=
    ncard_induce_incidenceSet_add h3 X x
  have hH_max : H.MaxDegreeLE 3 := fun x => Nat.le_of_add_right_le (hH_deg x).le
  have hH_min : ∀ x : X, 2 ≤ (H.incidenceSet x).ncard := fun x => by
    have := hH_deg x
    have := hminX x.val x.property
    omega
  have hH_hand := two_mul_card_induce_edges_add_edgeCut hloop h3 X
  have hH_cut_sum := sum_ncard_incidence_edgeCut (G := G) X
  let w : X → ℕ := fun x => 1 + (G.incidenceSet x.val ∩ G.edgeCut X).ncard
  have hw_le_M : ∀ x : X, w x ≤ M := fun x =>
    (Nat.add_le_add_left (hminX x.val x.property) 1).trans hM2
  obtain ⟨cmp, hsat⟩ := CappedCompression.exists_saturated (d := 3) (M := M) hH_max hw_le_M
  set Q := cmp.quotient
  have hcards_le_h : (Fintype.card cmp.blocks : ℝ) ≤ h := by
    have hblocks_le : cmp.blocks.card ≤ X.ncard := Nat.card_coe_set_eq X ▸ cmp.card_blocks_le
    rw [Fintype.card_coe]
    exact Nat.cast_le.mpr (hblocks_le.trans (ncard_le_card X))
  have hL_le := card_lowDegVertices_le hloop h3 hH_cut_sum (by omega) hsat
  have hQ3_le := card_degThreeVertices_add_edgeCut_le hloop hH_min hH_hand cmp
  -- Draw a concentrated paired Gaussian sample on `cmp.blocks` and lift `S_Q` back to `X`.
  obtain ⟨ω, hωV, hωB, hωS⟩ := exists_concentrated_blockSample cmp.quotient_maxDegreeLE q R
    (by exact_mod_cast (by omega : 1 ≤ M)) hη hcards_le_h large
    (blockVertexWeight_nonneg cmp) (blockVertexWeight_le cmp)
    (blockCutWeight_nonneg cmp) (blockCutWeight_le cmp)
  set S_Q : Set cmp.blocks := {B | ω ∈ blockSideEvent Q q R B}
  set X₁ : Set V := Subtype.val '' (cmp.blockOf ⁻¹' S_Q)
  set X₂ : Set V := Subtype.val '' (cmp.blockOf ⁻¹' S_Qᶜ)
  have hX₁_sub : X₁ ⊆ X := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
  have hX₂_sub : X₂ ⊆ X := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
  have hdisjX : Disjoint X₁ X₂ := disjoint_left.mpr fun _ ⟨x₁, hx₁, h1⟩ ⟨x₂, hx₂, h2⟩ =>
    hx₂ (Subtype.ext (h1.trans h2.symm) ▸ hx₁)
  have hunionX : X₁ ∪ X₂ = X := by
    ext v
    refine ⟨fun hv => hv.elim (fun h => hX₁_sub h) (fun h => hX₂_sub h), fun hv => ?_⟩
    by_cases hB : cmp.blockOf ⟨v, hv⟩ ∈ S_Q
    · exact Or.inl ⟨⟨v, hv⟩, hB, rfl⟩
    · exact Or.inr ⟨⟨v, hv⟩, hB, rfl⟩
  -- Deduce vertex and boundary balance for `X₁` and `X₂`.
  have hprob (B : cmp.blocks) : (pairedGaussian cmp.blocks).real (blockSideEvent Q q R B) = 1 / 2 :=
    measureReal_blockSideEvent_eq_half cmp.quotient_loopless cmp.quotient_maxDegreeLE hq hρ₀ hρ B
  have habs_of_sum {f : cmp.blocks → ℝ} {total : ℝ} (hsum : ∑ B, f B = total)
      (hω : ω ∉ weightedDeviation (pairedGaussian cmp.blocks) Finset.univ f
        (blockSideEvent Q q R) (η * h)) :
      |∑ B : cmp.blocks, f B * (blockSideEvent Q q R B).indicator 1 ω - 1 / 2 * total| < η * h := by
    have hmean : ∑ B : cmp.blocks, f B *
        (pairedGaussian cmp.blocks).real (blockSideEvent Q q R B) = 1 / 2 * total := by
      simp_rw [hprob, ← Finset.sum_mul, hsum]
      ring
    rw [← hmean]
    exact not_le.mp hω
  have hv_abs : |(X₁.ncard : ℝ) - 1 / 2 * (X.ncard : ℝ)| < η * h := by
    rw [ncard_lifted_eq_sum_vertexWeight cmp (blockSideEvent Q q R) ω]
    exact habs_of_sum (sum_blockVertexWeight cmp) hωV
  have hb_abs : |({e ∈ G.edgeCut X | endIn G X e ∈ X₁}.ncard : ℝ) -
      1 / 2 * ((G.edgeCut X).ncard : ℝ)| < η * h := by
    rw [ncard_endIn_lifted_eq_sum_cutWeight cmp (blockSideEvent Q q R) ω]
    exact habs_of_sum (sum_blockCutWeight cmp hH_cut_sum) hωB
  obtain ⟨hX₁_sz, hX₂_sz⟩ := le_half_add_of_abs_lt (ncard_eq_sub_of_union hdisjX hunionX) hv_abs
  obtain ⟨hbdry1_le, hbdry2_le⟩ :=
    le_half_add_of_abs_lt (ncard_edgeCut_endIn_eq_sub hdisjX hunionX) hb_abs
  -- Bound the internal quotient cut and assemble the `G.edgeCut` bounds for both parts.
  have hqCut_le : ((Q.edgeCut S_Q).ncard : ℝ) ≤
      2 * ((lowDegVertices Q).card : ℝ) +
        (((degThreeVertices Q).card : ℝ) * straddleBound ρ₀ + η * h) := by
    have hnat := ncard_edgeCut_blockSideEvent_le cmp.quotient_maxDegreeLE q R ω
    have hst := ncard_blockStradEvent_le cmp.quotient_loopless cmp.quotient_maxDegreeLE hq hρ₀
      hρ hωS
    cast_linarith only [hnat, hst]
  have hq3_le_h : ((degThreeVertices Q).card : ℝ) ≤ h :=
    (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (by simp))).trans hcards_le_h
  have hlyap_comb := quotient_cut_add_slack_le_lyap hδ hh_pos (by positivity) hM_real hηδ hstrad
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq3_le_h hL_le hQ3_le hqCut_le
  have cut_side {Z : Set V} (hZ : Z ⊆ X)
      (hint : (H.edgeCut {x : X | x.val ∈ Z}).ncard = (Q.edgeCut S_Q).ncard)
      (hbd : ({e ∈ G.edgeCut X | endIn G X e ∈ Z}.ncard : ℝ) ≤
        1 / 2 * ((G.edgeCut X).ncard : ℝ) + η * h) :
      ((G.edgeCut Z).ncard : ℝ) ≤ lyap gaussianCoefficient G X + δ / 2 * h := by
    rw [ncard_edgeCut_sub_cast_eq hZ, hint, lyap_def]
    linarith only [hbd, hlyap_comb]
  exact ⟨X₁, X₂,
    { disjoint := hdisjX
      union_eq := hunionX
      left_card_le := hX₁_sz
      right_card_le := hX₂_sz
      left_edgeCut_le := cut_side hX₁_sub (ncard_edgeCut_lifted_eq cmp S_Q) hbdry1_le
      right_edgeCut_le := cut_side hX₂_sub
        (by rw [ncard_edgeCut_lifted_eq cmp S_Qᶜ, Q.edgeCut_compl]) hbdry2_le }⟩

end Bisection

end Cslib.Circuits.Frontier.Carving

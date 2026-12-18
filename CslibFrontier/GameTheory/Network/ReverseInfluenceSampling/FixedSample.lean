/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.Trials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import CslibFrontier.Probability.Chernoff

/-!
# Fixed-sample reverse influence sampling

For a seed set fixed before sampling, the number of hits concentrates around
the sample size times its normalized influence. The bound allows a common upper
bound on the hit probability across several seed sets.

The original analysis below uses a fixed number of independent draws. A union
bound over all feasible sets controls the error for the data-dependent greedy
solution. The optimum is used only in the proof, where it is at least the seed budget.

## Main definitions

* `fixedSampleGreedy` runs greedy coverage after a fixed number of online searches.

## Main results

* `IndependentCascadeModel.card_le_influence` bounds influence below by the seed count.
* `IndependentCascadeModel.measure_fixedSampleGreedy_approx` treats the independent sample law.
* `IndependentCascadeModel.measure_rrCoverage_deviation` bounds both tails for a fixed sample size.
* `IndependentCascadeModel.measure_rrCoverage_uniform` controls all candidates on the same RR draws.
* `IndependentCascadeModel.fixedSampleGreedy_approx` proves the online output guarantee.
-/

public section

namespace Cslib.GameTheory.Network.IndependentCascadeModel

open Finset MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
  {G : Digraph V} (IC : IndependentCascadeModel G) [DecidableRel G.Adj]

/-- The mean hit indicator under the single-sample law, for use in concentration bounds. -/
theorem integral_rrHit (S : Finset V) :
    (∫ R, (if (S ∩ R).Nonempty then (1 : ℝ) else 0) ∂IC.rrLaw.toMeasure) =
      IC.influence S / Fintype.card V := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let A := {R : Finset V | (S ∩ R).Nonempty}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  rw [IC.influence_eq_card_mul_rr_hit, mul_div_cancel_left₀ _ hn,
    ← IC.rrLaw.toMeasure_apply_eq_toOuterMeasure_apply hA]
  simpa only [A, Set.indicator, Pi.one_apply, Set.mem_ofPred_eq, measureReal_def] using
    (integral_indicator_one (μ := IC.rrLaw.toMeasure) hA)

/-- Two-sided coverage bound for a fixed seed set and independent RR samples.
The scale `a` bounds the hit probability from above. The bound also holds at zero threshold. -/
theorem measure_rrCoverage_deviation (S : Finset V) {J : ℕ}
    {a η : ℝ} (hp : IC.influence S / Fintype.card V ≤ a)
    (hη : 0 ≤ η) (hη' : η ≤ 1) :
    (Measure.pi (fun _ : Fin J => IC.rrLaw.toMeasure)).real
      {ω | η * J * a ≤ |rrCoverage ω S - J * (IC.influence S / Fintype.card V)|} ≤
        2 * Real.exp (-(η ^ 2 * J * a / 5)) := by
  have h := Cslib.Probability.PMF.measure_pi_sum_abs_sub_ge_of_card_le
    IC.rrLaw (x := J) hη hη' (univ : Finset (Fin J)) (by simp [two_mul])
    _ (fun _ _ => by split <;> simp) (IC.integral_rrHit S) hp
  simpa [rrCoverage_eq_card_filter, ← sum_filter] using h

open Real Cslib.Algorithms.Lean.Submodular

/-- Simultaneous two-sided coverage bounds for an arbitrary finite family of seed sets.
The same indexed family of RR sets can be used to select a seed set after sampling. -/
theorem measure_rrCoverage_uniform (F : Finset (Finset V)) {J : ℕ}
    {a η : ℝ} (hp : ∀ S ∈ F, IC.influence S / Fintype.card V ≤ a)
    (hη : 0 ≤ η) (hη' : η ≤ 1) :
    1 - F.card * (2 * exp (-(η ^ 2 * J * a / 5))) ≤
      (Measure.pi (fun _ : Fin J => IC.rrLaw.toMeasure)).real
        {ω | ∀ S ∈ F, |rrCoverage ω S - J * (IC.influence S / Fintype.card V)| < η * J * a} := by
  let P := Measure.pi (fun _ : Fin J => IC.rrLaw.toMeasure)
  let bad (S : Finset V) := {ω : Fin J → Finset V |
    η * J * a ≤ |rrCoverage ω S - J * (IC.influence S / Fintype.card V)|}
  have bound := (measureReal_biUnion_finset_le (μ := P) F bad).trans
    (sum_le_sum fun S hS => IC.measure_rrCoverage_deviation S (J := J) (hp S hS) hη hη')
  rw [sum_const, nsmul_eq_mul] at bound
  have h := measureReal_compl (μ := P) (Set.toFinite (⋃ S ∈ F, bad S)).measurableSet
  rw [probReal_univ] at h
  refine (sub_le_sub_left bound 1).trans_eq (h.symm.trans ?_)
  congr 1
  ext ω
  simp [bad]

omit [Nonempty V] [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)] in
/-- Each seed reaches itself in every live graph. -/
theorem card_le_influence (S : Finset V) : (S.card : ℝ) ≤ IC.influence S := by
  classical
  rw [IC.influence_eq_sum_liveGraphWeight]
  calc
    _ = (∑ H : Digraph V, liveGraphWeight IC H) * S.card := by simp
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card (subset_liveReachable H S))) (liveGraphWeight_nonneg IC H)

private theorem failure_le {n k J L : ℕ} {ε β opt : ℝ} (hn : 0 < n) (hk : 0 < k)
    (hL : 0 < L) (he : 0 < ε) (hb : 0 < β) (hopt : k ≤ opt)
    (hJ : 20 * (n : ℝ) / (ε ^ 2 * k) * log (2 * L / β) ≤ J) :
    L * (2 * exp (-((ε / 2) ^ 2 * J * (opt / n) / 5))) ≤ β := by
  rw [exp_neg, ← mul_assoc, mul_inv_le_iff₀ (exp_pos _), ← div_le_iff₀' hb,
    ← log_le_iff_le_exp (by positivity)]
  calc
    _ ≤ (ε / 2) ^ 2 * J * ((k : ℝ) / n) / 5 := by
      field_simp at hJ ⊢
      linarith
    _ ≤ _ := by gcongr

-- Evaluate the fixed-set mean J · σ(X) / n at the optimum, greedy output and competitor.
-- The uniform bound compares cOpt and cG with μOpt and μG even after greedy selects its set.
private theorem transfer {μT μG cOpt cG μOpt ε : ℝ}
    (hl : |cOpt - μOpt| < ε / 2 * μOpt) (hu : |cG - μG| < ε / 2 * μOpt)
    (hg : (1 - exp (-1)) * cOpt ≤ cG) (hT : μT ≤ μOpt) (ha : 0 ≤ 1 - exp (-1) - ε) :
    (1 - exp (-1) - ε) * μT ≤ μG := by
  refine (mul_le_mul_of_nonneg_left hT ha).trans ?_
  have h := mul_le_mul_of_nonneg_left (abs_lt.mp hl).1.le
    (show 0 ≤ 1 - exp (-1) from sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num)))
  have hδ := (abs_nonneg _).trans_lt hl
  linarith only [h, hg, (abs_lt.mp hu).2, mul_pos (exp_pos (-1)) hδ]

/-- Original fixed-sample approximation guarantee. With the stated sample size, one
greedy solution competes with every feasible seed set with probability at least
`1 - β`. The sample size uses the number of feasible sets and the lower bound `k` on OPT. -/
theorem measure_fixedSampleGreedy_approx {k J : ℕ} {xs : List V} (hxs : xs.toFinset = univ)
    (hk : 0 < k) (hkn : k ≤ Fintype.card V)
    {ε β : ℝ} (he : 0 < ε) (hb : 0 < β)
    (hsize : 20 * (Fintype.card V : ℝ) / (ε ^ 2 * k) *
      log (2 * (#{S : Finset V | S.card ≤ k} : ℝ) / β) ≤ J) :
    1 - β ≤ (Measure.pi (fun _ : Fin J => IC.rrLaw.toMeasure)).real
      {ω | let Sg := submodularGreedy (rrCoverage ω) xs k
           Sg.card = k ∧ ∀ T : Finset V, T.card ≤ k →
             (1 - exp (-1) - ε) * IC.influence T ≤ IC.influence Sg} := by
  rcases le_or_gt (1 - exp (-1) - ε) 0 with ha | ha
  · refine (sub_le_self 1 hb.le).trans (probReal_univ.ge.trans (measureReal_mono ?_))
    intro ω _
    have hn (X : Finset V) := (Nat.cast_nonneg _).trans (IC.card_le_influence X)
    exact ⟨(submodularGreedy_rrCoverage_spec ω hxs hkn).1, fun T _ =>
      (mul_nonpos_of_nonpos_of_nonneg ha (hn T)).trans (hn _)⟩
  let F := univ.filter fun S : Finset V => S.card ≤ k
  have mem (S : Finset V) : S ∈ F ↔ S.card ≤ k := by simp [F]
  obtain ⟨Sk, _, hSk⟩ :=
    exists_subset_card_eq (show k ≤ (univ : Finset V).card by simpa using hkn)
  have hF : F.Nonempty := ⟨Sk, (mem Sk).mpr hSk.le⟩
  obtain ⟨Sopt, hSopt, hmax⟩ := exists_max_image F IC.influence hF
  have hopt : (k : ℝ) ≤ IC.influence Sopt :=
    (hSk ▸ IC.card_le_influence Sk : (k : ℝ) ≤ IC.influence Sk).trans
      (hmax Sk ((mem Sk).mpr hSk.le))
  let q := IC.influence Sopt / Fintype.card V
  have hp (S : Finset V) (hS : S ∈ F) : IC.influence S / Fintype.card V ≤ q :=
    div_le_div_of_nonneg_right (hmax S hS) (Nat.cast_nonneg _)
  have hf := failure_le Fintype.card_pos hk (card_pos.mpr hF) he hb hopt hsize
  refine (sub_le_sub_left hf 1).trans ((IC.measure_rrCoverage_uniform F (J := J) hp
    (half_pos he).le (by linarith [exp_pos (-1)])).trans (measureReal_mono ?_))
  intro ω hω
  let Sg := submodularGreedy (rrCoverage ω) xs k
  obtain ⟨hSg, hg⟩ := submodularGreedy_rrCoverage_spec ω hxs hkn
  refine ⟨hSg, fun T hT => ?_⟩
  have acc (X : Finset V) (hX : X ∈ F) :
      |rrCoverage ω X - J * (IC.influence X / Fintype.card V)| < ε / 2 * (J * q) := by
    rw [← mul_assoc]
    exact hω X hX
  -- Strict accuracy at the optimum rules out an empty sample on this event.
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h0 => by
    have h := (abs_nonneg _).trans_lt (acc Sopt hSopt)
    simp [h0] at h
  have h := transfer (acc Sopt hSopt)
    (acc Sg ((mem Sg).mpr hSg.le)) (hg Sopt ((mem Sopt).mp hSopt))
    (mul_le_mul_of_nonneg_left (hp T ((mem T).mpr hT)) (Nat.cast_nonneg J)) ha.le
  rw [mul_left_comm, ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < Fintype.card V)).mp
    ((mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < J)).mp h)

end Cslib.GameTheory.Network.IndependentCascadeModel

namespace Cslib.GameTheory.Network

open Cslib.Algorithms.Lean.Submodular Cslib.OracleComp Cslib.Probability Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (incoming : V → List V)

/-- Draw exactly `J` independent reverse reachable sets and greedily cover their indices.
The list `xs` specifies the order in which greedy considers candidates. -/
@[expose] noncomputable def fixedSampleGreedy (J k : ℕ) (xs : List V) :
    ProbOracleComp (fun _ : V × V => Bool) (Finset V) :=
  (fun ω => submodularGreedy (rrCoverage ω) xs k) <$> replicateFin J (rrDraw incoming)

namespace IndependentCascadeModel

variable {G : Digraph V} (IC : IndependentCascadeModel G) [DecidableRel G.Adj]

/-- Original fixed-sample RIS guarantee for the online sampler. Each duplicate-free row
contains all predecessors and greedy may choose any vertex. Fix `J` before sampling.
The sample size bound gives a simultaneous comparison with every feasible set.
The success probability lower bound is positive for `β < 1`, and the approximation
factor is positive for `ε < 1 - exp (-1)`. No stopping rule or runtime bound is involved. -/
theorem fixedSampleGreedy_approx (hadj : ∀ v w, G.Adj w v → w ∈ incoming v)
    (hn : ∀ v, (incoming v).Nodup) {k J : ℕ} {xs : List V} (hxs : xs.toFinset = univ)
    (hk : 0 < k) (hkn : k ≤ Fintype.card V)
    {ε β : ℝ} (he : 0 < ε) (hb : 0 < β)
    (hsize : 20 * (Fintype.card V : ℝ) / (ε ^ 2 * k) *
      Real.log (2 * (#{S : Finset V | S.card ≤ k} : ℝ) / β) ≤ J) :
    1 - β ≤ ((evalWith IC.rrHandler (fixedSampleGreedy incoming J k xs)).toOuterMeasure
      {Sg | Sg.card = k ∧ ∀ T : Finset V, T.card ≤ k →
        (1 - Real.exp (-1) - ε) * IC.influence T ≤ IC.influence Sg}).toReal := by
  let : MeasurableSpace (Finset V) := ⊤
  let : MeasurableSingletonClass (Finset V) := ⟨fun _ => trivial⟩
  rw [fixedSampleGreedy, evalWith_map, IC.evalWith_replicateFin_rrDraw incoming hadj hn,
    PMF.toOuterMeasure_map_apply,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet,
    PMF.toMeasure_pi]
  exact IC.measure_fixedSampleGreedy_approx hxs hk hkn he hb hsize

end IndependentCascadeModel

end Cslib.GameTheory.Network

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pointed ultralimits of metric spaces

For a family of pseudometric spaces `X k` with base points `o k` and an ultrafilter `ω` on the
index type, the *pointed ultralimit* (`Cslib.Ultralimit`) consists of the families `x k ∈ X k`
at bounded distance from the base points, with distance `lim_ω |x_k y_k|`. Families at distance
zero are identified. Bounded real families converge along an ultrafilter
(`Cslib.Ultralimit.tendsto_ulim`), so the distance is defined and satisfies the triangle
inequality in the limit.

For a non-principal ultrafilter on ℕ (`(ω : Filter ℕ) ≤ atTop`), the ultralimit is complete
(`Cslib.Ultralimit.completeSpace`). The proof is the usual diagonal argument: for a sequence `u`
with `|u_n u_m| < 2^{-N}` for `n, m ≥ N`, the indices `k` at which the first `N` terms are
`2^{-i}`-close are `ω`-large; at each `k` take the last `N ≤ k` with this property, and read the
limit sequence from `u_N` there.

Over an arbitrary ultrafilter, the ultralimit of complete spaces is complete
(`Cslib.Ultralimit.completeSpace_of_complete`). For a sequence `u` with
`|u_n u_{n+1}| < 2^{-n}`, change each representative of `u_{n+1}` back to that of `u_n` at the
indices where the two are farther than `2^{-n}` apart, an `ω`-small set. The modified
representatives are Cauchy at every index, and their pointwise limits are the limit of `u`.

Pointed ultralimits are among the closure properties of the classes of Hadamard spaces in
[OpenAI2026HamiltonianPermanent, Sections 6 and 7]: the tangent cones of Section 7.4 are realized
in ultralimits of rescaled spaces, and the cone of distance tables in the proof of Lemma 7.3 is
closed because the class is closed under ultralimits.

## Main definitions

* `Cslib.Ultralimit.ulim`: the limit of a real sequence along an ultrafilter.
* `Cslib.Ultralimit.Seq`: the sequences at bounded distance from the base points.
* `Cslib.Ultralimit`: the pointed ultralimit, a metric space.
* `Cslib.Ultralimit.mk`: the point of a bounded sequence.

## Main results

* `Cslib.Ultralimit.dist_mk`: the distance is the limit of the distances.
* `Cslib.Ultralimit.completeSpace`: completeness for a non-principal ultrafilter.
* `Cslib.Ultralimit.completeSpace_of_complete`: completeness of the ultralimit of complete spaces
  over any ultrafilter.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, I.5.53 and
  II.3.10][BridsonHaefliger1999]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Sections 6 and
  7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology

namespace Cslib

variable {ι : Type*}

namespace Ultralimit

/-! ### Limits of bounded real sequences -/

/-- The limit of a real sequence along an ultrafilter; for a bounded sequence it exists
(`Cslib.Ultralimit.tendsto_ulim`). -/
@[expose] noncomputable def ulim (ω : Ultrafilter ι) (f : ι → ℝ) : ℝ :=
  limUnder (ω : Filter ι) f

/-- **A bounded real sequence converges along an ultrafilter.** -/
theorem tendsto_ulim (ω : Ultrafilter ι) {f : ι → ℝ} {C : ℝ} (hf : ∀ k, |f k| ≤ C) :
    Tendsto f ω (𝓝 (ulim ω f)) := by
  refine tendsto_nhds_limUnder ?_
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (ω.map f)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 (univ_mem' fun k => abs_le.1 (hf k)))
  exact ⟨x, hx⟩

theorem ulim_eq (ω : Ultrafilter ι) {f : ι → ℝ} {a : ℝ} (h : Tendsto f ω (𝓝 a)) :
    ulim ω f = a :=
  h.limUnder_eq

/-! ### Bounded sequences -/

variable {X : ι → Type*} [∀ k, PseudoMetricSpace (X k)]

/-- The sequences at bounded distance from the base points `o`. -/
@[expose] def Seq (_ω : Ultrafilter ι) (o : ∀ k, X k) : Type _ :=
  {x : ∀ k, X k // ∃ C, ∀ k, dist (o k) (x k) ≤ C}

variable {ω : Ultrafilter ι} {o : ∀ k, X k}

namespace Seq

/-- The distances of two bounded sequences are bounded. -/
private theorem exists_bound (x y : Seq ω o) : ∃ C, ∀ k, |dist (x.val k) (y.val k)| ≤ C := by
  obtain ⟨Cx, hx⟩ := x.property
  obtain ⟨Cy, hy⟩ := y.property
  refine ⟨Cx + Cy, fun k => ?_⟩
  rw [abs_of_nonneg dist_nonneg]
  linarith [dist_triangle_left (x.val k) (y.val k) (o k), hx k, hy k]

private theorem tendsto_dist (x y : Seq ω o) :
    Tendsto (fun k => dist (x.val k) (y.val k)) ω
      (𝓝 (ulim ω fun k => dist (x.val k) (y.val k))) :=
  tendsto_ulim ω (exists_bound x y).choose_spec

/-- The distance of two bounded sequences, the limit of their distances. -/
noncomputable instance : PseudoMetricSpace (Seq ω o) where
  dist x y := ulim ω fun k => dist (x.val k) (y.val k)
  dist_self x := by
    refine ulim_eq ω ?_
    simp only [dist_self]
    exact tendsto_const_nhds
  dist_comm x y := by
    simp only [dist_comm (x.val _)]
  dist_triangle x y z := by
    exact le_of_tendsto_of_tendsto' (tendsto_dist x z) ((tendsto_dist x y).add (tendsto_dist y z))
      fun k => dist_triangle _ _ _

/-- A bound that holds `ω`-almost everywhere bounds the limit distance. -/
private theorem dist_le_of_eventually {x y : Seq ω o} {c : ℝ}
    (h : ∀ᶠ k in (ω : Filter ι), dist (x.val k) (y.val k) ≤ c) : dist x y ≤ c := by
  change (ulim ω fun k => dist (x.val k) (y.val k)) ≤ c
  exact le_of_tendsto (tendsto_dist x y) h

/-- A distance below `c` in the limit is below `c` at `ω`-almost every index. -/
private theorem eventually_dist_lt {x y : Seq ω o} {c : ℝ} (h : dist x y < c) :
    ∀ᶠ k in (ω : Filter ι), dist (x.val k) (y.val k) < c := by
  change (ulim ω fun k => dist (x.val k) (y.val k)) < c at h
  exact (tendsto_dist x y).eventually (gt_mem_nhds h)

/-- **Completeness.** For a non-principal ultrafilter, the bounded sequences form a complete
space: the diagonal argument. -/
private theorem completeSpace {X : ℕ → Type*} [∀ k, PseudoMetricSpace (X k)] {ω : Ultrafilter ℕ}
    {o : ∀ k, X k} (hω : (ω : Filter ℕ) ≤ atTop) : CompleteSpace (Seq ω o) := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun N => by positivity) fun u hu => ?_
  -- The indices at which the first `N` terms are close.
  let A : ℕ → Set ℕ := fun N => {k | N ≤ k ∧ ∀ i j, i ≤ j → j ≤ N →
    dist ((u i).val k) ((u j).val k) < (1 / 2 : ℝ) ^ i}
  have hA : ∀ N, A N ∈ (ω : Filter ℕ) := by
    intro N
    have hge : {k | N ≤ k} ∈ (ω : Filter ℕ) := hω (mem_atTop N)
    have hpairs : ∀ i j, i ≤ j → j ≤ N →
        {k | dist ((u i).val k) ((u j).val k) < (1 / 2 : ℝ) ^ i} ∈ (ω : Filter ℕ) :=
      fun i j hij _ => eventually_dist_lt (hu i i j le_rfl hij)
    have hfin : {k | ∀ i j, i ≤ j → j ≤ N →
        dist ((u i).val k) ((u j).val k) < (1 / 2 : ℝ) ^ i} ∈ (ω : Filter ℕ) := by
      have : {k | ∀ i j, i ≤ j → j ≤ N →
          dist ((u i).val k) ((u j).val k) < (1 / 2 : ℝ) ^ i} =
          ⋂ i ∈ Finset.range (N + 1), ⋂ j ∈ Finset.range (N + 1),
            {k | i ≤ j → dist ((u i).val k) ((u j).val k) < (1 / 2 : ℝ) ^ i} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
        exact ⟨fun h i _ j hj hij => h i j hij (Nat.lt_succ_iff.1 hj),
          fun h i j hij hj => h i (Nat.lt_succ_of_le (hij.trans hj)) j (Nat.lt_succ_of_le hj) hij⟩
      rw [this]
      refine (Finset.iInter_mem_sets _).2 fun i _ => (Finset.iInter_mem_sets _).2 fun j hj => ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      by_cases hij : i ≤ j
      · exact mem_of_superset (hpairs i j hij hjN) fun k hk _ => hk
      · exact univ_mem' fun k h => absurd h hij
    exact inter_mem hge hfin
  -- The last `N ≤ k` at which the first `N` terms are close.
  let n : ℕ → ℕ := fun k => Nat.findGreatest (fun N => k ∈ A N) k
  have hA0 : ∀ k, k ∈ A 0 := fun k => ⟨Nat.zero_le k, fun i j hij hj => by
    have hi : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi hj0
    simp⟩
  have hn : ∀ k, k ∈ A (n k) := fun k => Nat.findGreatest_spec (P := fun N => k ∈ A N)
    (Nat.zero_le k) (hA0 k)
  have hle : ∀ N k, k ∈ A N → N ≤ n k := fun N k hk =>
    Nat.le_findGreatest hk.1 hk
  -- The limit sequence.
  have hbound : ∃ C, ∀ k, dist (o k) ((u (n k)).val k) ≤ C := by
    obtain ⟨C, hC⟩ := (u 0).property
    refine ⟨C + 1, fun k => ?_⟩
    have h0 := (hn k).2 0 (n k) (Nat.zero_le _) le_rfl
    simp only [pow_zero] at h0
    linarith [dist_triangle (o k) ((u 0).val k) ((u (n k)).val k), hC k]
  let q : Seq ω o := ⟨fun k => (u (n k)).val k, hbound⟩
  refine ⟨q, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N + 1, fun M hM => ?_⟩
  have hclose : dist (u M) q ≤ (1 / 2 : ℝ) ^ M := by
    refine dist_le_of_eventually (Filter.mem_of_superset (hA M) fun k hk => ?_)
    exact ((hn k).2 M (n k) (hle M k hk) le_rfl).le
  calc dist (u M) q ≤ (1 / 2 : ℝ) ^ M := hclose
    _ ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ < ε := hN

/-- **Completeness for complete factors.** Over any ultrafilter, the bounded sequences in
complete spaces form a complete space: modify the representatives of a fast Cauchy sequence
off `ω`-large sets so that consecutive ones are close at every index. -/
private theorem completeSpace_of_complete [∀ k, CompleteSpace (X k)] :
    CompleteSpace (Seq ω o) := by
  classical
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hlt : r < 1 := by norm_num [r]
  refine Metric.complete_of_convergent_controlled_sequences (fun n => r ^ n)
    (fun n => pow_pos hr n) fun u hu => ?_
  -- The representatives, changed back to the previous one where a step is long.
  let v : ℕ → ∀ k, X k := Nat.rec (u 0).val fun n prev k =>
    if dist (prev k) ((u (n + 1)).val k) ≤ r ^ n then (u (n + 1)).val k else prev k
  have hv (n : ℕ) : ∀ᶠ k in (ω : Filter ι), v n k = (u n).val k := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih, eventually_dist_lt (hu n n (n + 1) le_rfl (by omega))]
        with k hk hstep
      change (if dist (v n k) _ ≤ _ then _ else _) = _
      rw [hk, ite_eq_left hstep.le]
  have step (k : ι) (n : ℕ) : dist (v n k) (v (n + 1) k) ≤ 1 * r ^ n := by
    change dist _ (if _ then _ else _) ≤ _
    split_ifs with h
    · simpa using h
    · change dist (v n k) (v n k) ≤ 1 * r ^ n
      simpa using pow_nonneg hr.le n
  -- The pointwise limits.
  choose q hq using fun k => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r 1 hlt
    (f := fun n => v n k) (step k))
  have close (n : ℕ) (k : ι) := dist_le_of_le_geometric_of_tendsto r 1 hlt (step k) (hq k) n
  obtain ⟨B, hB⟩ := (u 0).property
  let limit : Seq ω o := ⟨q, B + 1 / (1 - r), fun k =>
    (dist_triangle (o k) (v 0 k) (q k)).trans (add_le_add (hB k) (by simpa using close 0 k))⟩
  refine ⟨limit, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hlt).div_const (1 - r)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by simpa using hε)))
  refine ⟨N, fun n hn => lt_of_le_of_lt (dist_le_of_eventually ?_) (hN n hn)⟩
  filter_upwards [hv n] with k hk
  change dist ((u n).val k) (q k) ≤ _
  simpa only [← hk, one_mul] using close n k

end Seq

end Ultralimit

variable {X : ι → Type*} [∀ k, PseudoMetricSpace (X k)]

/-- The *pointed ultralimit* of the spaces `X k` with base points `o k` along `ω`: the bounded
sequences, with sequences at distance zero identified. -/
@[expose] def Ultralimit (ω : Ultrafilter ι) (o : ∀ k, X k) : Type _ :=
  SeparationQuotient (Ultralimit.Seq ω o)

namespace Ultralimit

variable {ω : Ultrafilter ι} {o : ∀ k, X k}

noncomputable instance : MetricSpace (Ultralimit ω o) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (Seq ω o)))

/-- The point of the ultralimit given by a bounded sequence. -/
@[expose] noncomputable def mk (x : Seq ω o) : Ultralimit ω o := SeparationQuotient.mk x

theorem mk_surjective : Function.Surjective (mk : Seq ω o → Ultralimit ω o) :=
  SeparationQuotient.surjective_mk

/-- **The distance in the ultralimit** is the limit of the distances. -/
theorem dist_mk (x y : Seq ω o) :
    dist (mk x) (mk y) = ulim ω fun k => dist (x.val k) (y.val k) :=
  rfl

theorem tendsto_dist_mk (x y : Seq ω o) :
    Tendsto (fun k => dist (x.val k) (y.val k)) ω (𝓝 (dist (mk x) (mk y))) := by
  rw [dist_mk]
  exact Seq.tendsto_dist x y

/-- The base point of the ultralimit. -/
@[expose] noncomputable def base (ω : Ultrafilter ι) (o : ∀ k, X k) : Ultralimit ω o :=
  mk ⟨o, 0, fun k => by simp⟩

/-- **Completeness** of the pointed ultralimit for a non-principal ultrafilter. -/
theorem completeSpace {X : ℕ → Type*} [∀ k, PseudoMetricSpace (X k)] {ω : Ultrafilter ℕ}
    {o : ∀ k, X k} (hω : (ω : Filter ℕ) ≤ atTop) : CompleteSpace (Ultralimit ω o) :=
  haveI := Seq.completeSpace (o := o) hω
  inferInstanceAs (CompleteSpace (SeparationQuotient (Seq ω o)))

/-- **Completeness** of the pointed ultralimit of complete spaces over any ultrafilter. -/
instance completeSpace_of_complete [∀ k, CompleteSpace (X k)] : CompleteSpace (Ultralimit ω o) :=
  haveI := Seq.completeSpace_of_complete (ω := ω) (o := o)
  inferInstanceAs (CompleteSpace (SeparationQuotient (Seq ω o)))

end Ultralimit

end Cslib

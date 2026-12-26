/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BucketWeight
public import CslibFrontier.MachineLearning.UniformLearning.LowDegree
public import CslibFrontier.MachineLearning.UniformLearning.MembershipQuery
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The Goldreich–Levin bucket search for heavy Fourier coefficients

This module implements the bucket search of Goldreich and Levin [GoldreichLevin1989]
[O'Donnell, Section 3.5][ODonnell2014] and its sample/query analysis, factored out of
`CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour` without spectral-norm or
decision-tree dependencies.

The bucket of a set `S ⊆ J` is the family of sets `U` with `U ∩ J = S`, and its weight is the
bucket weight (`BitString.bucketWeight`, O'Donnell's `W^{S | J̄}` with `J̄` the complement of `J`).
Starting from the bucket of all sets, the search adds the coordinates one at a time, splitting each
surviving bucket `S` of `J` into the buckets `S` and `insert i S` of `insert i J`, and keeps the
buckets whose estimated weight is at least `θ² / 2` (`UniformLearning.bucketSearch`). On accurate
estimates, the bucket search finds the heavy sets and keeps few buckets: a set `U` with
`|f̂(U)| ≥ θ` contributes `θ²` to each of its buckets, so it is never discarded when every level's
estimate of its bucket reaches the threshold (`UniformLearning.inter_mem_bucketSearch`), and when
the estimates at a level are within `θ² / 4` every surviving bucket weighs more than `θ² / 4`
(`UniformLearning.lt_bucketWeight_of_mem_bucketSearch`), so at most `4 / θ²` buckets survive there
(`UniformLearning.mul_card_bucketSearch_le_one`). At the last level a bucket is a single set `U`,
of weight `f̂(U)²` (`BitString.bucketWeight_univ`). So if every estimate is within `θ² / 4`, the
found sets satisfy the list guarantees of the Goldreich–Levin Theorem: every `U` with `|f̂(U)| ≥ θ`,
only sets with `|f̂(U)| > θ / 2`, and at most `4 / θ²` of them
(`UniformLearning.mem_kmCandidates_of_sq_le_sq`, `UniformLearning.lt_sq_of_mem_kmCandidates`,
`UniformLearning.mul_card_kmCandidates_le_one`).

The weights are estimated from samples `(x, y, z) : KMTriple ι` of three independent uniform
points, as the average of `f (x, z) χ_S(x) f (y, z) χ_S(y)` (`UniformLearning.bucketEstimate`,
`BitString.bucketWeight_eq_expect_sample`), where `(x, z)` takes the coordinates in `J` from `x`
and the others from `z`. By Hoeffding's inequality one estimate from `(2 / γ²) log (2 / δ)`
samples, reading `f` at two points each, is within `γ` except with probability `δ`
(`UniformLearning.uniform_abs_bucketEstimate_sub_ge_le_of_log`, the sample bound in the proof of
[O'Donnell, Proposition 3.40][ODonnell2014]). The same `m` samples serve every bucket of every
level, so the queries (`UniformLearning.kmQueries`) are non-adaptive and number `m (2 n + 3)` for
`n` coordinates (`UniformLearning.length_kmQueries`), including the `m` first-coordinate points `x`
used by `UniformLearning.sampleCoeff` and the Kushilevitz–Mansour hypothesis. Hoeffding's
inequality and a union bound make all `(n + 2) 2 ^ n` estimates accurate except with probability at
most `2 (n + 2) 2 ^ n exp (-m θ⁴ / 32)` (`UniformLearning.uniform_not_accurate_le`), giving the
query and sample step toward the Goldreich–Levin Theorem
(`UniformLearning.uniform_not_kmCandidatesTree_heavy_le_of_log`).
See `KushilevitzMansour.QueryTime` for the capped polynomial-time oracle implementation.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.KMTriple`: a sample triple of three points in `ι → Bool`.
* `Cslib.MachineLearning.UniformLearning.bucketSearch`: the bucket search of Goldreich–Levin and
  Kushilevitz–Mansour.
* `Cslib.MachineLearning.UniformLearning.bucketEstimate`,
  `Cslib.MachineLearning.UniformLearning.sampleCoeff`: the empirical bucket weights and Fourier
  coefficients of the samples.
* `Cslib.MachineLearning.UniformLearning.kmCandidates`,
  `Cslib.MachineLearning.UniformLearning.kmCandidatesTree`: the bucket search on samples and as a
  non-adaptive query tree.
* `Cslib.MachineLearning.UniformLearning.KMAccurate`: accurate samples.

## Main results

* `Cslib.MachineLearning.UniformLearning.inter_mem_bucketSearch`,
  `Cslib.MachineLearning.UniformLearning.lt_bucketWeight_of_mem_bucketSearch`,
  `Cslib.MachineLearning.UniformLearning.mul_card_bucketSearch_le_one`: on accurate estimates, the
  bucket search finds the heavy sets and keeps only heavy buckets, hence few.
* `Cslib.MachineLearning.UniformLearning.mem_kmCandidates_of_sq_le_sq`,
  `Cslib.MachineLearning.UniformLearning.lt_sq_of_mem_kmCandidates`,
  `Cslib.MachineLearning.UniformLearning.mul_card_kmCandidates_le_one`: the found sets on accurate
  samples.
* `Cslib.MachineLearning.UniformLearning.depth_kmCandidatesTree_le`: the query tree makes at most
  `m (2 n + 3)` queries.
* `Cslib.MachineLearning.UniformLearning.uniform_abs_bucketEstimate_sub_ge_le`,
  `Cslib.MachineLearning.UniformLearning.uniform_abs_bucketEstimate_sub_ge_le_of_log`,
  `Cslib.MachineLearning.UniformLearning.uniform_abs_sampleCoeff_sub_ge_le`: Hoeffding bounds for
  one bucket weight and one sample Fourier coefficient.
* `Cslib.MachineLearning.UniformLearning.uniform_not_accurate_le`,
  `Cslib.MachineLearning.UniformLearning.uniform_not_accurate_le_of_log`: the samples are accurate
  with high probability.
* `Cslib.MachineLearning.UniformLearning.uniform_not_kmCandidatesTree_heavy_le_of_log`: the query
  and sample step toward the Goldreich–Levin Theorem [O'Donnell, Section 3.5][ODonnell2014],
  with the runtime of the capped algorithm certified in `KushilevitzMansour.QueryTime`.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [W. Hoeffding, *Probability inequalities for sums of bounded random
  variables*][Hoeffding1963]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability
open scoped BigOperators ENNReal

variable {ι : Type*} {m : ℕ}

/-! ### The bucket search -/

section BucketSearch

variable [DecidableEq ι]

/-- The sets of coordinates weighed by the bucket search over the list `l`: the sets of
coordinates of the suffixes of `l`, from `l` itself down to the empty list. -/
@[expose] def searchLevels : List ι → List (Finset ι)
  | [] => [∅]
  | i :: l => insert i l.toFinset :: searchLevels l

@[simp] theorem length_searchLevels (l : List ι) : (searchLevels l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [searchLevels, ih]

/-- The coordinates of `l` are its first level. -/
theorem toFinset_mem_searchLevels (l : List ι) : l.toFinset ∈ searchLevels l := by
  cases l with
  | nil => simp [searchLevels]
  | cons i l => simp [searchLevels]

private theorem card_searchLevels_le (l : List ι) :
    #(searchLevels l).toFinset ≤ #l.toFinset + 1 := by
  induction l with
  | nil => simp [searchLevels]
  | cons i l ih =>
    rw [searchLevels, List.toFinset_cons, List.toFinset_cons]
    by_cases h : i ∈ l.toFinset
    · rwa [insert_eq_of_mem h,
        insert_eq_of_mem (List.mem_toFinset.mpr (toFinset_mem_searchLevels l))]
    · rw [card_insert_of_notMem h]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

/-- **The bucket search** of Goldreich–Levin and Kushilevitz–Mansour over the list `l` of
coordinates, given estimates `est J S` of the bucket weights `W^{S | J̄}` and a threshold `τ`.
Starting from the bucket of all sets, it adds the coordinates of `l` from the last to the first,
splits each surviving bucket `S` of `J` into the buckets `S` and `insert i S` of `insert i J`, and
keeps the buckets whose estimated weight is at least `τ`. -/
@[expose] noncomputable def bucketSearch (est : Finset ι → Finset ι → ℝ) (τ : ℝ) :
    List ι → Finset (Finset ι)
  | [] => ({∅} : Finset (Finset ι)).filter fun S => τ ≤ est ∅ S
  | i :: l => (bucketSearch est τ l ∪ (bucketSearch est τ l).image (insert i)).filter
      fun S => τ ≤ est (insert i l.toFinset) S

/-- The bucket search reads the estimates only at its levels. -/
theorem bucketSearch_congr {est est' : Finset ι → Finset ι → ℝ} {τ : ℝ} {l : List ι}
    (h : ∀ J ∈ searchLevels l, ∀ S, est J S = est' J S) :
    bucketSearch est τ l = bucketSearch est' τ l := by
  induction l with
  | nil =>
    simp only [searchLevels, List.mem_singleton, forall_eq] at h
    simp only [bucketSearch, h]
  | cons i l ih =>
    simp only [searchLevels, List.mem_cons, forall_eq_or_imp] at h
    simp only [bucketSearch, ih h.2, h.1]

/-- Every bucket kept by the search over `l` has estimated weight at least `τ` at the level of
the coordinates of `l`. -/
theorem le_of_mem_bucketSearch {est : Finset ι → Finset ι → ℝ} {τ : ℝ} {l : List ι}
    {S : Finset ι} (hS : S ∈ bucketSearch est τ l) : τ ≤ est l.toFinset S := by
  cases l with
  | nil => exact (mem_filter.1 hS).2
  | cons i l =>
    rw [List.toFinset_cons]
    exact (mem_filter.1 hS).2

/-- **Completeness of the bucket search**: if at every level `J` the bucket of `U ∩ J` has
estimated weight at least `τ`, then the search over `l` keeps the bucket `U ∩ l`. -/
theorem inter_mem_bucketSearch {est : Finset ι → Finset ι → ℝ} {τ : ℝ} {l : List ι}
    {U : Finset ι} (h : ∀ J ∈ searchLevels l, τ ≤ est J (U ∩ J)) :
    U ∩ l.toFinset ∈ bucketSearch est τ l := by
  induction l with
  | nil =>
    simp only [searchLevels, List.mem_singleton, forall_eq, inter_empty] at h
    simp [bucketSearch, h]
  | cons i l ih =>
    simp only [searchLevels, List.mem_cons, forall_eq_or_imp] at h
    rw [List.toFinset_cons]
    refine mem_filter.2 ⟨?_, h.1⟩
    by_cases hi : i ∈ U
    · rw [inter_insert_of_mem hi]
      exact mem_union_right _ (mem_image_of_mem _ (ih h.2))
    · rw [inter_insert_of_notMem hi]
      exact mem_union_left _ (ih h.2)

variable [Fintype ι]

/-- **A kept bucket is heavy**: if the estimate of the bucket weight of `S` at the level of the
coordinates of `l` is within `θ² / 4`, and the search over `l` with threshold `θ² / 2` keeps `S`,
then the bucket weighs more than `θ² / 4`. -/
theorem lt_bucketWeight_of_mem_bucketSearch (F : (ι → Bool) → ℝ) {θ : ℝ}
    {est : Finset ι → Finset ι → ℝ} {l : List ι} {S : Finset ι}
    (hW : |est l.toFinset S - bucketWeight F l.toFinset S| < θ ^ 2 / 4)
    (hS : S ∈ bucketSearch est (θ ^ 2 / 2) l) :
    θ ^ 2 / 4 < bucketWeight F l.toFinset S := by
  have h₁ := le_of_mem_bucketSearch hS
  have h₂ := (abs_lt.1 hW).2
  linarith

/-- **Few buckets survive**: if the estimates at the level of the coordinates of `l` are within
`θ² / 4` of the bucket weights of a Boolean function, then the search over `l` with threshold
`θ² / 2` keeps at most `4 / θ²` buckets. -/
theorem mul_card_bucketSearch_le_one (f : (ι → Bool) → Bool) {θ : ℝ} (est : Finset ι → Finset ι → ℝ)
    (l : List ι)
    (hW : ∀ S, |est l.toFinset S - bucketWeight (fun x => signVal (f x)) l.toFinset S| <
      θ ^ 2 / 4) :
    θ ^ 2 / 4 * #(bucketSearch est (θ ^ 2 / 2) l) ≤ 1 := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hS (S : Finset ι) (hS : S ∈ bucketSearch est (θ ^ 2 / 2) l) :
      θ ^ 2 / 4 ≤ bucketWeight F l.toFinset S :=
    (lt_bucketWeight_of_mem_bucketSearch F (hW S) hS).le
  calc θ ^ 2 / 4 * #(bucketSearch est (θ ^ 2 / 2) l)
      = ∑ _S ∈ bucketSearch est (θ ^ 2 / 2) l, θ ^ 2 / 4 := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ S ∈ bucketSearch est (θ ^ 2 / 2) l, bucketWeight F l.toFinset S := sum_le_sum hS
    _ ≤ ∑ U, fourierCoeff F U ^ 2 := sum_bucketWeight_le F _ _
    _ = 1 := sum_fourierCoeff_sq_signVal f

end BucketSearch

/-! ### Empirical bucket estimation and candidate listing -/

variable (ι) in
/-- A sample triple `(x, y, z)` of three points in the Boolean cube `ι → Bool` used to estimate
bucket weights and Fourier coefficients in Goldreich–Levin and Kushilevitz–Mansour. -/
abbrev KMTriple : Type _ :=
  (ι → Bool) × (ι → Bool) × (ι → Bool)

variable [Fintype ι] [DecidableEq ι]

/-- The empirical estimate of the bucket weight `W^{S | J̄}` of `g`, read as signs, from the
samples `ω j = (x, y, z)`: the average of `g (x, z) χ_S(x) g (y, z) χ_S(y)`, where `(x, z)` takes
the coordinates in `J` from `x` and the others from `z`. -/
@[expose] noncomputable def bucketEstimate (g : (ι → Bool) → Bool) (ω : Fin m → KMTriple ι)
    (J S : Finset ι) : ℝ :=
  (∑ j,
    let (x, y, z) := ω j
    signVal (g (J.piecewise x z)) * chi ℝ S x *
      (signVal (g (J.piecewise y z)) * chi ℝ S y)) / m

/-- The empirical Fourier coefficient of `g` on `S` from the first points of the samples. -/
@[expose] noncomputable def sampleCoeff (g : (ι → Bool) → Bool) (ω : Fin m → KMTriple ι)
    (S : Finset ι) : ℝ :=
  empiricalCoeff (examples g fun j => (ω j).1) S

/-- The sets found by the Kushilevitz–Mansour algorithm with threshold `θ`: the bucket search over
all coordinates, keeping the buckets with estimated weight at least `θ² / 2`. -/
noncomputable def kmCandidates (g : (ι → Bool) → Bool) (θ : ℝ) (ω : Fin m → KMTriple ι) :
    Finset (Finset ι) :=
  bucketSearch (bucketEstimate g ω) (θ ^ 2 / 2) (univ : Finset ι).toList

/-- The points queried by the Kushilevitz–Mansour algorithm: the first point `x` of each sample,
and the points `(x, z)` and `(y, z)` of each sample `(x, y, z)` at every level `J` of the
search. -/
noncomputable def kmQueries (ω : Fin m → KMTriple ι) : List (ι → Bool) :=
  (List.finRange m).map (fun j => (ω j).1) ++
    (searchLevels (univ : Finset ι).toList).flatMap fun J =>
      (List.finRange m).flatMap fun j =>
        let (x, y, z) := ω j
        [J.piecewise x z, J.piecewise y z]

/-- The algorithm queries `m (2 n + 3)` points for `n` coordinates. -/
theorem length_kmQueries (ω : Fin m → KMTriple ι) :
    (kmQueries ω).length = m * (2 * Fintype.card ι + 3) := by
  have hlen (J : Finset ι) :
      ((List.finRange m).map fun j =>
        (let (x, y, z) := ω j; [J.piecewise x z, J.piecewise y z]).length) =
      (List.finRange m).map fun _ => 2 :=
    List.map_congr_left fun j _ => by rcases ω j with ⟨x, y, z⟩; rfl
  simp only [kmQueries, List.length_append, List.length_map, List.length_finRange,
    List.length_flatMap, hlen, List.map_const', List.sum_replicate, smul_eq_mul,
    length_searchLevels, length_toList, card_univ]
  ring

/-- The first coordinate `(ω j).1` of every sample triple is among the queried points. -/
theorem mem_kmQueries_fst (ω : Fin m → KMTriple ι) (j : Fin m) :
    (ω j).1 ∈ kmQueries ω :=
  List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)

/-- The found sets depend only on the values of the target at the queried points. -/
theorem kmCandidates_congr (θ : ℝ) (ω : Fin m → KMTriple ι)
    {g g' : (ι → Bool) → Bool} (h : ∀ x ∈ kmQueries ω, g x = g' x) :
    kmCandidates g θ ω = kmCandidates g' θ ω := by
  have hmem (J : Finset ι) (hJ : J ∈ searchLevels (univ : Finset ι).toList) (j : Fin m)
      (p : ι → Bool)
      (hp : p ∈ (let (x, y, z) := ω j; [J.piecewise x z, J.piecewise y z])) :
      g p = g' p :=
    h p (List.mem_append_right _ (List.mem_flatMap.2
      ⟨J, hJ, List.mem_flatMap.2 ⟨j, List.mem_finRange j, hp⟩⟩))
  refine bucketSearch_congr fun J hJ S => ?_
  simp only [bucketEstimate]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hωj : ω j with ⟨x, y, z⟩
  have h₁ : g (J.piecewise x z) = g' (J.piecewise x z) :=
    hmem J hJ j _ (by simp [hωj])
  have h₂ : g (J.piecewise y z) = g' (J.piecewise y z) :=
    hmem J hJ j _ (by simp [hωj])
  simp only [h₁, h₂]

/-- **The Goldreich–Levin bucket search** with threshold `θ` on the samples `ω`, as a query tree:
query the target at the points `kmQueries ω`, then output the sets found by the bucket search on
the answers. Its queries are non-adaptive; its running time is not certified. -/
noncomputable def kmCandidatesTree (θ : ℝ) (ω : Fin m → KMTriple ι) :
    DecisionTree (ι → Bool) (Finset (Finset ι)) :=
  DecisionTree.queryAll (fun g => kmCandidates g θ ω) (kmQueries ω) fun _ => false

/-- Run on the target `f`, the query tree outputs `kmCandidates f θ ω`. -/
theorem eval_kmCandidatesTree (θ : ℝ) (f : (ι → Bool) → Bool) (ω : Fin m → KMTriple ι) :
    (kmCandidatesTree θ ω).eval f = kmCandidates f θ ω :=
  DecisionTree.eval_queryAll_of_congr (fun _ _ h => kmCandidates_congr θ ω h) _ f

/-- The query tree makes at most `m (2 n + 3)` membership queries for `n` coordinates. -/
theorem depth_kmCandidatesTree_le (θ : ℝ) (ω : Fin m → KMTriple ι) :
    (kmCandidatesTree θ ω).depth ≤ m * (2 * Fintype.card ι + 3) :=
  (DecisionTree.depth_queryAll_le _ _ _).trans_eq (length_kmQueries ω)

/-! ### Accuracy and Hoeffding tail bounds -/

/-- Accuracy of the estimates for a specified search order and of every sample coefficient. -/
@[expose] def KMAccurateOn (l : List ι) (f : (ι → Bool) → Bool) (γ : ℝ)
    (ω : Fin m → KMTriple ι) : Prop :=
  (∀ J ∈ searchLevels l, ∀ S,
      |bucketEstimate f ω J S - bucketWeight (fun x => signVal (f x)) J S| < γ) ∧
    ∀ S, |sampleCoeff f ω S - fourierCoeff (fun x => signVal (f x)) S| < γ

/-- The samples `ω` are *accurate* for `f` at precision `γ`: every bucket estimate at every level
of the search over all coordinates, and every sample coefficient, is within `γ` of its value. -/
@[expose] def KMAccurate (f : (ι → Bool) → Bool) (γ : ℝ) (ω : Fin m → KMTriple ι) : Prop :=
  KMAccurateOn (univ : Finset ι).toList f γ ω

/-- On samples accurate at precision `θ² / 4`, the found sets include every set whose coefficient
has square at least `θ²`. -/
theorem mem_kmCandidates_of_sq_le_sq (f : (ι → Bool) → Bool) {θ : ℝ}
    {ω : Fin m → KMTriple ι} (hω : KMAccurate f (θ ^ 2 / 4) ω)
    {U : Finset ι} (hU : θ ^ 2 ≤ fourierCoeff (fun x => signVal (f x)) U ^ 2) :
    U ∈ kmCandidates f θ ω := by
  have huniv : ((univ : Finset ι).toList).toFinset = univ := toList_toFinset _
  have h := inter_mem_bucketSearch (est := bucketEstimate f ω) (τ := θ ^ 2 / 2)
    (l := (univ : Finset ι).toList) (U := U) fun J hJ => by
      have h₁ := (abs_lt.1 (hω.1 J hJ (U ∩ J))).1
      have h₂ := sq_fourierCoeff_le_bucketWeight (fun x => signVal (f x)) J U
      nlinarith
  rwa [huniv, inter_univ] at h

/-- On samples accurate at precision `θ² / 4`, every found set has a coefficient of square above
`θ² / 4`: at the last level a bucket is a single set, of weight `f̂(U)²`. -/
theorem lt_sq_of_mem_kmCandidates (f : (ι → Bool) → Bool) {θ : ℝ}
    {ω : Fin m → KMTriple ι} (hω : KMAccurate f (θ ^ 2 / 4) ω)
    {U : Finset ι} (hU : U ∈ kmCandidates f θ ω) :
    θ ^ 2 / 4 < fourierCoeff (fun x => signVal (f x)) U ^ 2 := by
  have h := lt_bucketWeight_of_mem_bucketSearch _ (hω.1 _ (toFinset_mem_searchLevels _) U) hU
  rwa [toList_toFinset, bucketWeight_univ] at h

/-- On samples accurate at precision `θ² / 4`, at most `4 / θ²` sets are found. -/
theorem mul_card_kmCandidates_le_one (f : (ι → Bool) → Bool) {θ : ℝ}
    {ω : Fin m → KMTriple ι} (hω : KMAccurate f (θ ^ 2 / 4) ω) :
    θ ^ 2 / 4 * #(kmCandidates f θ ω) ≤ 1 :=
  mul_card_bucketSearch_le_one f _ _ fun S => hω.1 _ (toFinset_mem_searchLevels _) S

omit [Fintype ι] [DecidableEq ι] in
/-- A product of two signs and two characters has absolute value at most one. -/
private theorem abs_signVal_mul_chi_mul_le_one (a b : Bool) (S : Finset ι) (x y : ι → Bool) :
    |signVal a * chi ℝ S x * (signVal b * chi ℝ S y)| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_mul, abs_signVal, abs_signVal, abs_chi, abs_chi]
  norm_num

/-- **Estimating a bucket weight**, the sample bound in the proof of
[O'Donnell, Proposition 3.40][ODonnell2014]: from `m > 0` samples of three independent uniform
points, the empirical bucket weight of `f` on `S` with respect to `J` is off from the bucket weight
of `f` read as signs, O'Donnell's `W^{S | J̄}[f]` when `S ⊆ J` and `0` otherwise, by at least `γ`
with probability at most `2 exp (-m γ² / 2)`, by Hoeffding's inequality. The estimate reads `f`
at the two points `(x, z)` and `(y, z)` of each sample. -/
theorem uniform_abs_bucketEstimate_sub_ge_le (hm : 0 < m) (f : (ι → Bool) → Bool)
    (J S : Finset ι) {γ : ℝ} (hγ : 0 ≤ γ) :
    (PMF.uniformOfFintype (Fin m → KMTriple ι)).toOuterMeasure
      {ω | γ ≤ |bucketEstimate f ω J S - bucketWeight (fun x => signVal (f x)) J S|} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * γ ^ 2) / 2)) := by
  have h := PMF.uniform_abs_sum_div_sub_expect_ge_le (m := m) hm
    (fun ((x, y, z) : KMTriple ι) =>
      signVal (f (J.piecewise x z)) * chi ℝ S x * (signVal (f (J.piecewise y z)) * chi ℝ S y))
    (fun (x, y, z) => abs_signVal_mul_chi_mul_le_one _ _ S _ _) hγ
  rwa [show (𝔼 p : KMTriple ι,
      let (x, y, z) := p
      signVal (f (J.piecewise x z)) * chi ℝ S x * (signVal (f (J.piecewise y z)) * chi ℝ S y)) =
      bucketWeight (fun x => signVal (f x)) J S by
    rw [bucketWeight_eq_expect_sample]] at h

/-- **Estimating a sample Fourier coefficient**: from `m > 0` samples of three independent uniform
points, the empirical Fourier coefficient of `f` on `S` from the first points of the samples
deviates from `f̂(S)` by at least `γ` with probability at most `2 exp (-m γ² / 2)`. -/
theorem uniform_abs_sampleCoeff_sub_ge_le (hm : 0 < m) (f : (ι → Bool) → Bool)
    (S : Finset ι) {γ : ℝ} (hγ : 0 ≤ γ) :
    (PMF.uniformOfFintype (Fin m → KMTriple ι)).toOuterMeasure
      {ω | γ ≤ |sampleCoeff f ω S - fourierCoeff (fun x => signVal (f x)) S|} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * γ ^ 2) / 2)) := by
  have h := PMF.uniform_abs_sum_div_sub_expect_ge_le (m := m) hm
    (fun p : KMTriple ι => signVal (f p.1) * chi ℝ S p.1)
    (fun p => by rw [abs_mul, abs_signVal, abs_chi, one_mul]) hγ
  have hmean : 𝔼 p : KMTriple ι, signVal (f p.1) * chi ℝ S p.1 =
      fourierCoeff (fun x => signVal (f x)) S := by
    rw [← univ_product_univ, expect_product]
    exact expect_congr rfl fun x _ => expect_const univ_nonempty (signVal (f x) * chi ℝ S x)
  rwa [hmean] at h

/-- **Estimating a bucket weight with confidence**, the sample bound in the proof of
[O'Donnell, Proposition 3.40][ODonnell2014]: from `m ≥ (2 / γ²) log (2 / δ)` samples, the
empirical bucket weight is within `γ` of `W^{S | J̄}[f]` for `S ⊆ J` (and of `0` otherwise)
except with probability at most `δ`. The estimate reads `f` at `2 m` points; queries and time are
not certified here. -/
theorem uniform_abs_bucketEstimate_sub_ge_le_of_log (f : (ι → Bool) → Bool) (J S : Finset ι)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hm : 2 / γ ^ 2 * Real.log (2 / δ) ≤ m) :
    (PMF.uniformOfFintype (Fin m → KMTriple ι)).toOuterMeasure
      {ω | γ ≤ |bucketEstimate f ω J S - bucketWeight (fun x => signVal (f x)) J S|} ≤
        ENNReal.ofReal δ := by
  refine toOuterMeasure_le_ofReal_of_mul_log one_le_two (by positivity) hδ hm fun hm_pos =>
    (uniform_abs_bucketEstimate_sub_ge_le hm_pos f J S hγ.le).trans_eq ?_
  congr 3
  field_simp

/-- **The samples are accurate with high probability**: `m > 0` samples fail to be accurate at
precision `θ² / 4` with probability at most `2 (n + 2) 2 ^ n exp (-m θ⁴ / 32)` for `n`
coordinates. -/
theorem uniform_not_accurate_le {l : List ι}
    (f : (ι → Bool) → Bool) (θ : ℝ) (m : ℕ) (hm : 0 < m) :
    (PMF.uniformOfFintype (Fin m → KMTriple ι)).toOuterMeasure
      {ω | ¬ KMAccurateOn l f (θ ^ 2 / 4) ω} ≤
      ENNReal.ofReal (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι *
        Real.exp (-(m * θ ^ 4) / 32)) := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set n := Fintype.card ι
  set P := PMF.uniformOfFintype (Fin m → KMTriple ι)
  set c : ℝ := 2 * Real.exp (-(m * θ ^ 4) / 32) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hγ : (0 : ℝ) ≤ θ ^ 2 / 4 := by positivity
  have hexp : -(m * (θ ^ 2 / 4) ^ 2) / 2 = -(m * θ ^ 4) / 32 := by ring
  set A := (searchLevels l).toFinset
  let E_bucket : Set (Fin m → KMTriple ι) :=
    {ω | ∃ p ∈ A ×ˢ (univ : Finset (Finset ι)),
      θ ^ 2 / 4 ≤ |bucketEstimate f ω p.1 p.2 - bucketWeight F p.1 p.2|}
  let E_coeff : Set (Fin m → KMTriple ι) :=
    {ω | ∃ S ∈ (univ : Finset (Finset ι)), θ ^ 2 / 4 ≤ |sampleCoeff f ω S - fourierCoeff F S|}
  have hbucket : (P.toOuterMeasure E_bucket).toReal ≤
      (#(A ×ˢ (univ : Finset (Finset ι))) : ℝ) * c :=
    PMF.toOuterMeasure_toReal_le_card_mul P (A ×ˢ univ)
      (fun p => {ω | θ ^ 2 / 4 ≤ |bucketEstimate f ω p.1 p.2 - bucketWeight F p.1 p.2|})
      (fun _ h => h) fun p _ => by
        ennreal_to_real using hexp ▸ uniform_abs_bucketEstimate_sub_ge_le hm f p.1 p.2 hγ
  have hcoeff : (P.toOuterMeasure E_coeff).toReal ≤ (#(univ : Finset (Finset ι)) : ℝ) * c :=
    PMF.toOuterMeasure_toReal_le_card_mul P univ
      (fun S => {ω | θ ^ 2 / 4 ≤ |sampleCoeff f ω S - fourierCoeff F S|})
      (fun _ h => h) fun S _ => by
        ennreal_to_real using hexp ▸ uniform_abs_sampleCoeff_sub_ge_le hm f S hγ
  have hA : (#A : ℝ) ≤ n + 1 := by
    exact_mod_cast (card_searchLevels_le l).trans (Nat.succ_le_succ (card_le_univ _))
  clear_value c
  ennreal_to_real
  have hunion := PMF.toOuterMeasure_toReal_le_add P (E := {ω | ¬ KMAccurateOn l f (θ ^ 2 / 4) ω})
    (s := E_bucket) (t := E_coeff) fun ω hω => by
      simp only [Set.mem_ofPred_eq, KMAccurateOn, not_and_or, not_forall, not_lt] at hω
      rcases hω with ⟨J, hJ, S, hS⟩ | ⟨S, hS⟩
      · exact Or.inl ⟨(J, S), mem_product.2 ⟨List.mem_toFinset.2 hJ, mem_univ S⟩, hS⟩
      · exact Or.inr ⟨S, mem_univ S, hS⟩
  have hcard : (#(A ×ˢ (univ : Finset (Finset ι))) : ℝ) + (#(univ : Finset (Finset ι)) : ℝ) ≤
      (n + 2) * 2 ^ n := by
    rw [card_product, Nat.cast_mul, card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith [show (0 : ℝ) ≤ 2 ^ n by positivity]
  calc (P.toOuterMeasure {ω | ¬ KMAccurateOn l f (θ ^ 2 / 4) ω}).toReal
      ≤ ((#(A ×ˢ (univ : Finset (Finset ι))) : ℝ) + (#(univ : Finset (Finset ι)) : ℝ)) * c := by
        linarith
    _ ≤ ((n + 2) * 2 ^ n) * c := by gcongr
    _ = _ := by rw [hcdef]; ring

/-- **Enough samples are accurate**: for `n` coordinates, `θ > 0` and `δ > 0`, from
`m ≥ (32 / θ⁴) log (2 (n + 2) 2 ^ n / δ)` samples, the samples fail to be accurate at precision
`θ² / 4` with probability at most `δ`. -/
theorem uniform_not_accurate_le_of_log_on {l : List ι}
    (f : (ι → Bool) → Bool) {θ δ : ℝ} (hθ : 0 < θ)
    (hδ : 0 < δ) {m : ℕ}
    (hm : 32 / θ ^ 4 * Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m) :
    (PMF.uniformOfFintype (Fin m → KMTriple ι)).toOuterMeasure
      {ω | ¬ KMAccurateOn l f (θ ^ 2 / 4) ω} ≤ ENNReal.ofReal δ := by
  have hK : (1 : ℝ) ≤ 2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι := by
    have hpow : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  refine toOuterMeasure_le_ofReal_of_mul_log hK (by positivity) hδ hm fun hm_pos =>
    (uniform_not_accurate_le (l := l) f θ m hm_pos).trans_eq ?_
  congr 3
  field_simp

/-- The bound for the default order of the entire coordinate set. -/
theorem uniform_not_accurate_le_of_log (f : (ι → Bool) → Bool) {θ δ : ℝ} (hθ : 0 < θ)
    (hδ : 0 < δ) {m : ℕ}
    (hm : 32 / θ ^ 4 * Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m) :
    (PMF.uniformOfFintype (Fin m → KMTriple ι)).toOuterMeasure
      {ω | ¬ KMAccurate f (θ ^ 2 / 4) ω} ≤ ENNReal.ofReal δ :=
  uniform_not_accurate_le_of_log_on (l := (univ : Finset ι).toList) f hθ hδ hm

/-- **Listing the large Fourier coefficients** by the bucket search of Goldreich and Levin
[GoldreichLevin1989], the query and sample step toward the Goldreich–Levin Theorem
[O'Donnell, Section 3.5][ODonnell2014]: for `n` coordinates and `τ > 0`, from
`m ≥ (32 / τ⁴) log (2 (n + 2) 2 ^ n / δ)` uniform samples, except with probability at most `δ`,
the query tree `kmCandidatesTree τ ω` run on the target `f` outputs every set `U` with
`|f̂(U)| ≥ τ`, only sets with `|f̂(U)| > τ / 2`, and at most `4 / τ²` sets. The tree makes at most
`m (2 n + 3)` non-adaptive membership queries (`depth_kmCandidatesTree_le`), polynomially many in
`n`, `1 / τ` and `log (1 / δ)`; these bounds are loose for the search alone.
This tree has no cap on the number of buckets. The polynomial-time implementation in
`KushilevitzMansour.QueryTime` uses an explicit cap. -/
theorem uniform_not_kmCandidatesTree_heavy_le_of_log (f : (ι → Bool) → Bool) {τ δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ) {m : ℕ}
    (hm : 32 / τ ^ 4 * Real.log (2 * (Fintype.card ι + 2) * 2 ^ Fintype.card ι / δ) ≤ m) :
    (PMF.uniformOfFintype (Fin m → KMTriple ι)).toOuterMeasure
      {ω | ¬ ((∀ U, τ ≤ |fourierCoeff (fun x => signVal (f x)) U| →
            U ∈ (kmCandidatesTree τ ω).eval f) ∧
          (∀ U ∈ (kmCandidatesTree τ ω).eval f,
            τ / 2 < |fourierCoeff (fun x => signVal (f x)) U|) ∧
          τ ^ 2 / 4 * #((kmCandidatesTree τ ω).eval f) ≤ 1)} ≤ ENNReal.ofReal δ := by
  simp only [eval_kmCandidatesTree]
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono ?_).trans
    (uniform_not_accurate_le_of_log f hτ hδ hm)
  intro ω hω hacc
  refine hω ⟨fun U hU => mem_kmCandidates_of_sq_le_sq f hacc ?_, fun U hU => ?_,
    mul_card_kmCandidates_le_one f hacc⟩
  · rwa [sq_le_sq, abs_of_pos hτ]
  · have h := lt_sq_of_mem_kmCandidates f hacc hU
    rw [← abs_of_pos (half_pos hτ), ← sq_lt_sq, div_pow]
    linarith

end Cslib.MachineLearning.UniformLearning

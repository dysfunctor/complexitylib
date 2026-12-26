/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.BoundedBuckets
public import CslibFrontier.MachineLearning.UniformLearning.MembershipOracle
public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Goldreich–Levin algorithm on a polynomial-time oracle machine

The machine samples independent triples of binary words. At each prefix length
it asks two queries per triple, then uses the bounded deterministic search.
The same triples serve all levels. The search uses only integer arithmetic.

## Main definitions

* `listHeavyAtPrecision` chooses the sample count from the requested precision.
* `listHeavy` generates the triples, queries the target and emits the mask list.
* `querySpectrum` also labels the first point of each triple for coefficient estimation.

## Main results

* `isOraclePPTOn_listHeavyAtPrecision` certifies the worst-case polynomial clock.
* `listHeavyAtPrecision_failure_le` bounds the probability of an incorrect list.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.5, pp. 83–85. The attribution to
  Goldreich and Levin [GoldreichLevin1989] appears on p. 92.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset Cslib.Probability Turing.MultiTapeTM

/-- Three unary parameters with the first two framed. The list search uses
dimension, inverse weight parameter and sample count. The circuit learner
uses dimension, class bound and inverse accuracy before preprocessing. -/
abbrev encSearchParams := encProd encUnary (encProd encUnary encUnary)

private abbrev Words := List Bool × List Bool × List Bool

private abbrev encWords := encProd encBits (encProd encBits encBits)

private noncomputable def sampleWords (n : ℕ) : ProbComp Words := do
  let x ← sampleList n
  let y ← sampleList n
  (fun z => (x, y, z)) <$> sampleList n

private def queryRow (k : ℕ) (t : Words) : FunctionOracleComp Unit (List Bool × Bool) := do
  let a ← List.take 1 <$> ProbOracleComp.query ((), t.1.take k ++ t.2.2.drop k)
  let b ← List.take 1 <$> ProbOracleComp.query ((), t.2.1.take k ++ t.2.2.drop k)
  pure (t.1.zipWith Bool.xor t.2.1, a.headD false ^^ b.headD false)

private def queryLevel (ts : List Words) (i : ℕ) :
    FunctionOracleComp Unit (ℕ × BucketRows) :=
  (fun rows => (i, rows)) <$> ts.mapM (queryRow (i + 1))

private def queryData (n d : ℕ) (ts : List Words) : FunctionOracleComp Unit BucketInput := do
  let base ← ts.mapM (queryRow 0)
  let levels ← (List.range n).reverse.mapM (queryLevel ts)
  pure ⟨n, d, base, levels⟩

/-- Goldreich–Levin with a specified number of independent triples. Use
`d = ⌈8/τ²⌉` for a positive threshold `τ`. -/
noncomputable def listHeavy (n d m : ℕ) : FunctionOracleComp Unit (List (List Bool)) := do
  let ts ← ProbOracleComp.sample (OracleComp.replicate m (sampleWords n))
  boundedBuckets <$> queryData n d ts

private theorem isOraclePPTOn_queryRow :
    IsOraclePPTOn (encProd encUnary encWords) (encProd encBits encBool)
      (fun p => queryRow p.1 p.2) := by
  have hread : IsOraclePPTOn (Operation := Unit) encBits encBits
      (fun x => List.take 1 <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  unfold encWords
  realize_ppt [queryRow]

private theorem isOraclePPTOn_queryLevel :
    IsOraclePPTOn (encProd (encList encWords) encUnary) (encProd encUnary encBucketRows)
      (fun p => queryLevel p.1 p.2) := by
  unfold queryLevel
  apply IsOraclePPTOn.pair'
  · apply IsOraclePPTOn.mapMWith (item := encWords)
    · realize_ppt
    · apply isOraclePPTOn_queryRow.preprocess
        (prepare := fun p : (List Words × ℕ) × Words => (p.1.2 + 1, p.2))
      realize_ppt
  · realize_ppt

private theorem isOraclePPTOn_queryData :
    IsOraclePPTOn (encProd encSearchParams (encList encWords))
      encBucketInput (fun p => queryData p.1.1 p.1.2.1 p.2) := by
  unfold queryData
  apply IsOraclePPTOn.bind_with (middle := encBucketRows)
  · apply IsOraclePPTOn.mapMWith (item := encWords)
    · realize_ppt
    · apply isOraclePPTOn_queryRow.preprocess
        (prepare := fun p : ((ℕ × ℕ × ℕ) × List Words) × Words => (0, p.2))
      realize_ppt
  · apply IsOraclePPTOn.bind_with (middle := encList (encProd encUnary encBucketRows))
    · apply IsOraclePPTOn.mapMWith (item := encUnary)
      · realize_ppt
      · apply isOraclePPTOn_queryLevel.preprocess
          (prepare := fun p : (((ℕ × ℕ × ℕ) × List Words) × BucketRows) × ℕ =>
            (p.1.1.2, p.2))
        realize_ppt
    · realize_ppt

/-- The polynomial clock includes all sampling, query preparation, reply processing
and the full capped search. All three parameters are given in unary. -/
theorem isOraclePPTOn_listHeavy :
    IsOraclePPTOn encSearchParams (encList encBits)
      (fun p => listHeavy p.1 p.2.1 p.2.2) := by
  unfold listHeavy
  apply IsOraclePPTOn.bind_with (middle := encList encWords)
  · unfold encWords
    realize_ppt [sampleWords]
  · exact isOraclePPTOn_queryData.map computableInPolyTime_boundedBuckets

/-- Compute the sample count internally from the dimension and unary precision
`d = ⌈8/τ²⌉`. Only these two inputs are needed for the list guarantee. -/
noncomputable def listHeavyAtPrecision (n d : ℕ) : FunctionOracleComp Unit (List (List Bool)) :=
  listHeavy n d (44 * d ^ 2 * (n + 2))

/-- The clock includes computing the sample count. The dimension is framed
and the precision follows it, both in unary. -/
theorem isOraclePPTOn_listHeavyAtPrecision :
    IsOraclePPTOn (encProd encUnary encUnary) (encList encBits)
      (fun p => listHeavyAtPrecision p.1 p.2) := by
  apply isOraclePPTOn_listHeavy.preprocess
    (prepare := fun p : ℕ × ℕ => (p.1, p.2, 44 * p.2 ^ 2 * (p.1 + 2)))
  unfold encSearchParams
  simp only [sq]
  realize_ppt

variable {n m d : ℕ}

private def toWords (t : KMTriple (Fin n)) : Words :=
  (List.ofFn t.1, List.ofFn t.2.1, List.ofFn t.2.2)

private theorem eval_sampleWords (n : ℕ) :
    ProbComp.eval (sampleWords n) =
      (PMF.uniformOfFintype (KMTriple (Fin n))).map toWords := by
  simp only [sampleWords, ProbComp.eval_bind, ProbComp.eval_map, eval_sampleList,
    uniformList, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.uniformOfFintype_bind_map]
  rfl

private def searchOrder (n k : ℕ) := ((List.finRange n).take k).reverse

private theorem searchOrder_succ {k : ℕ} (hk : k < n) :
    searchOrder n (k + 1) = ⟨k, hk⟩ :: searchOrder n k := by
  rw [searchOrder, List.take_succ_eq_append_getElem (by simpa using hk)]
  simp [searchOrder]

private theorem mem_searchOrder {k : ℕ} (hk : k ≤ n) (i : Fin n) :
    i ∈ (searchOrder n k).toFinset ↔ i.val < k := by
  induction k with
  | zero => simp [searchOrder]
  | succ k ih =>
    rw [searchOrder_succ hk, List.toFinset_cons, mem_insert, ih (by omega), Fin.ext_iff]
    dsimp
    omega

private theorem splice (x z : BitString n) {k : ℕ} (hk : k ≤ n) :
    (List.ofFn x).take k ++ (List.ofFn z).drop k =
      List.ofFn ((searchOrder n k).toFinset.piecewise x z) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk, Nat.add_sub_of_le hk]
  intro i _ hi
  simp only [List.getElem_ofFn, Finset.piecewise, mem_searchOrder hk]
  by_cases h : i < k
  · rw [List.getElem_append_left (by simpa [Nat.min_eq_left hk] using h),
      List.getElem_take, List.getElem_ofFn, ite_eq_left h]
  · rw [List.getElem_append_right (by simp [Nat.min_eq_left hk, not_lt.mp h]),
      List.getElem_drop, List.getElem_ofFn, ite_eq_right h]
    congr 1
    apply Fin.ext
    simp [Nat.min_eq_left hk, Nat.add_sub_of_le (not_lt.mp h)]

private theorem run_rows (f : BooleanFunction n) (ω : Fin m → KMTriple (Fin n)) {k : ℕ}
    (hk : k ≤ n) :
    ((List.ofFn fun j => toWords (ω j)).mapM (queryRow k)).run (membershipOracle f) =
      pure (bucketRows f ω (searchOrder n k).toFinset) := by
  simp only [ProbOracleComp.run_mapM, queryRow, ProbOracleComp.run_map,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, membershipOracle,
    ProbOracleComp.run_pure, map_pure, pure_bind, List.mapM_pure, List.map_ofFn,
    Function.comp_def, toWords, splice _ _ hk, ofList_ofFn]
  rfl

private theorem run_levels (f : BooleanFunction n) (ω : Fin m → KMTriple (Fin n)) {k : ℕ}
    (hk : k ≤ n) :
    ((List.range k).reverse.mapM (queryLevel (List.ofFn fun j => toWords (ω j)))).run
      (membershipOracle f) = pure (bucketSchedule f ω (searchOrder n k)) := by
  induction k with
  | zero => simp [searchOrder, bucketSchedule, ProbOracleComp.run_pure]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.mapM_cons]
    simp only [ProbOracleComp.run_bind, queryLevel, ProbOracleComp.run_map, run_rows f ω hk,
      ProbOracleComp.run_pure, map_pure, pure_bind, ih (by omega), searchOrder_succ hk,
      bucketSchedule, List.toFinset_cons]

private theorem run_queryData (f : BooleanFunction n) (d : ℕ) (ω : Fin m → KMTriple (Fin n)) :
    (queryData n d (List.ofFn fun j => toWords (ω j))).run (membershipOracle f) =
      pure (bucketInput f ω d (List.finRange n).reverse) := by
  simp only [queryData, ProbOracleComp.run_bind, run_rows f _ (Nat.zero_le _),
    run_levels f _ le_rfl, ProbOracleComp.run_pure, pure_bind]
  simp [searchOrder, bucketInput,
    List.take_of_length_le (show (List.finRange n).length ≤ n by simp)]

/-- Exact output law on a membership oracle, including the joint distribution of all
levels with their shared random source. -/
theorem eval_listHeavy (f : BooleanFunction n) (d m : ℕ) :
    ProbComp.eval ((listHeavy n d m).run (membershipOracle f)) =
      (PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).map
        (fun ω => boundedBuckets (bucketInput f ω d (List.finRange n).reverse)) := by
  rw [listHeavy, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ProbComp.eval_replicate_of_uniform m _ _ (eval_sampleWords n)]
  simp only [PMF.bind_map, Function.comp_def, ProbOracleComp.run_map, run_queryData,
    map_pure, ProbComp.eval_pure]
  rfl

private def labelFirst (t : Words) : FunctionOracleComp Unit (List Bool × Bool) := do
  let a ← List.take 1 <$> ProbOracleComp.query ((), t.1)
  pure (t.1, a.headD false)

/-- Run the same search and retain the first point of each triple with its label
for empirical estimation on the selected masks. -/
noncomputable def querySpectrum (n d m : ℕ) :
    FunctionOracleComp Unit (List (List Bool) × BucketRows) := do
  let ts ← ProbOracleComp.sample (OracleComp.replicate m (sampleWords n))
  let masks ← boundedBuckets <$> queryData n d ts
  let rows ← ts.mapM labelFirst
  pure (masks, rows)

/-- The additional batch of membership queries preserves the polynomial clock. -/
theorem isOraclePPTOn_querySpectrum :
    IsOraclePPTOn encSearchParams
      (encProd (encList encBits) encBucketRows) (fun p => querySpectrum p.1 p.2.1 p.2.2) := by
  have hread : IsOraclePPTOn (Operation := Unit) encBits encBits
      (fun x => List.take 1 <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hl : IsOraclePPTOn encWords (encProd encBits encBool) labelFirst := by
    unfold encWords
    realize_ppt [labelFirst]
  unfold querySpectrum
  apply IsOraclePPTOn.bind_with (middle := encList encWords)
  · unfold encWords
    realize_ppt [sampleWords]
  · apply IsOraclePPTOn.bind_with (middle := encList encBits)
    · exact isOraclePPTOn_queryData.map computableInPolyTime_boundedBuckets
    · apply IsOraclePPTOn.bind_with (middle := encBucketRows)
      · apply IsOraclePPTOn.mapMWith (item := encWords)
        · realize_ppt
        · apply hl.preprocess (prepare := Prod.snd)
          realize_ppt
      · realize_ppt

/-- Joint law of the list and the labeled points, without an independence assumption. -/
theorem eval_querySpectrum (f : BooleanFunction n) (d m : ℕ) :
    ProbComp.eval ((querySpectrum n d m).run (membershipOracle f)) =
      (PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).map fun ω =>
        (boundedBuckets (bucketInput f ω d (List.finRange n).reverse),
          List.ofFn fun j => (List.ofFn (ω j).1, f (ω j).1)) := by
  rw [querySpectrum, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ProbComp.eval_replicate_of_uniform m _ _ (eval_sampleWords n)]
  simp only [PMF.bind_map, Function.comp_def, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    run_queryData, map_pure, pure_bind, ProbOracleComp.run_mapM, labelFirst,
    ProbOracleComp.run_query, membershipOracle, ProbOracleComp.run_pure, List.mapM_pure,
    List.map_ofFn, ProbComp.eval_pure]
  simp only [toWords, ofList_ofFn]
  rfl

/-- A polynomial number of samples suffices for accuracy at every prefix and for
all individual coefficients. -/
theorem uniform_not_accurate_prefix_le (f : BooleanFunction n) (hd : 0 < d)
    (hm : 44 * d ^ 2 * (n + 2) ≤ m) :
    (PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).toOuterMeasure
      {ω | ¬ KMAccurateOn (List.finRange n).reverse f (1 / d) ω} ≤
        ENNReal.ofReal (1 / 10) := by
  have hlog : Real.log (2 * (n + 2 : ℝ) * 2 ^ n / (1 / 10)) ≤ 22 * (n + 2 : ℝ) := by
    rw [show 2 * (n + 2 : ℝ) * 2 ^ n / (1 / 10) = 20 * (n + 2) * 2 ^ n by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [Real.log_le_self (show 0 ≤ 20 * (n + 2 : ℝ) by positivity),
      mul_le_mul_of_nonneg_left (Real.log_le_self (show (0 : ℝ) ≤ 2 by norm_num))
        (Nat.cast_nonneg (α := ℝ) n)]
  have hθ : 0 < √(4 / (d : ℝ)) := by positivity
  have he : √(4 / (d : ℝ)) ^ 2 / 4 = 1 / d := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  simp_rw [← he]
  refine uniform_not_accurate_le_of_log_on f hθ (by norm_num) ?_
  rw [Fintype.card_fin, show 32 / √(4 / (d : ℝ)) ^ 4 = 2 * d ^ 2 by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    field_simp
    ring]
  refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
  calc
    _ = 44 * (d : ℝ) ^ 2 * (n + 2) := by ring
    _ ≤ m := by exact_mod_cast hm

/-- **Goldreich–Levin** [O'Donnell, §3.5, p. 83][ODonnell2014]. On the Boolean
membership oracle, the machine outputs every mask with coefficient magnitude at
least `τ`, only masks of magnitude above `τ/2`, and at most `4/τ²` masks, except
with probability at most `1/10`. -/
theorem listHeavy_failure_le (f : BooleanFunction n) {τ : ℝ} (hτ : 0 < τ)
    (hd : d = ⌈8 / τ ^ 2⌉₊) (hm : 44 * d ^ 2 * (n + 2) ≤ m) :
    (ProbComp.eval ((listHeavy n d m).run (membershipOracle f))).toOuterMeasure
      {ws | ¬ IsHeavyList f τ ws} ≤ ENNReal.ofReal (1 / 10) := by
  subst d
  have hd' : 0 < ⌈8 / τ ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [eval_listHeavy, PMF.toOuterMeasure_map_apply]
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono ?_).trans
    (uniform_not_accurate_prefix_le f hd' hm)
  intro ω h hω
  apply h
  refine isHeavyList_boundedBuckets (lt_of_lt_of_le (by positivity) hm) f hτ
    ?_ ?_ ω (l := (List.finRange n).reverse) ?_ hω.1
  · rw [mul_comm]
    exact le_trans (by norm_num : (5 : ℝ) ≤ 8)
      ((div_le_iff₀ (by positivity)).mp (Nat.le_ceil _))
  · intro hlarge
    have h3 : (3 : ℝ) < ⌈8 / τ ^ 2⌉₊ := by exact_mod_cast hlarge
    have he := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one
      (show 0 ≤ 8 / τ ^ 2 by positivity)) (sq_pos_of_pos hτ)
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hτ))] at he
    linarith [mul_lt_mul_of_pos_left h3 (sq_pos_of_pos hτ)]
  · ext i
    simp

/-- The precision-only learner meets the list guarantee without a sample-count input. -/
theorem listHeavyAtPrecision_failure_le (f : BooleanFunction n) {τ : ℝ}
    (hτ : 0 < τ) :
    (ProbComp.eval ((listHeavyAtPrecision n ⌈8 / τ ^ 2⌉₊).run (membershipOracle f))).toOuterMeasure
      {ws | ¬ IsHeavyList f τ ws} ≤ ENNReal.ofReal (1 / 10) :=
  listHeavy_failure_le f hτ rfl le_rfl

end Cslib.MachineLearning.UniformLearning

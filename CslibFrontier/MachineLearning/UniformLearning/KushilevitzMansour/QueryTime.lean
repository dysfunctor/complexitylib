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
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Goldreich–Levin algorithm on a polynomial-time oracle machine

The machine samples independent triples of binary words. At each prefix length
it asks two queries per triple, then uses the bounded deterministic search.
The same triples serve all levels. The search uses exact rational arithmetic.

## Main definitions

* `listHeavy` generates the triples, queries the target and emits the mask list.

## Main results

* `isOraclePPTOn_listHeavy` certifies the worst-case polynomial clock.
* `listHeavy_failure_le` bounds the probability of an incorrect list.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.5, pp. 83–85.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset Cslib.Probability Turing.MultiTapeTM

/-- Search parameters (n,d,m) in unary. Frame the dimension, then the
inverse weight parameter, leaving the sample count unframed. -/
abbrev encSearchParams := encProd encUnary (encProd encUnary encUnary)

/-- Three binary words, representing one independent sample triple. -/
abbrev KMTriplet := List Bool × List Bool × List Bool

private abbrev encWords := encProd encBits (encProd encBits encBits)

/-- Sample three independent uniform n-bit words. -/
noncomputable def sampleWords (n : ℕ) : ProbComp KMTriplet := do
  let x ← sampleList n
  let y ← sampleList n
  (fun z => (x, y, z)) <$> sampleList n

/-- Sampling all three words is polynomial in the unary width. -/
theorem isPPTOn_sampleWords :
    IsPPTOn encUnary (encProd encBits (encProd encBits encBits)) sampleWords := by
  realize_ppt [sampleWords]

private def queryRow (read : List Bool → ℚ) (cap k : ℕ) (t : KMTriplet) :
    FunctionOracleComp Unit (List Bool × ℚ) := do
  let a ← List.take cap <$> ProbOracleComp.query ((), t.1.take k ++ t.2.2.drop k)
  let b ← List.take cap <$> ProbOracleComp.query ((), t.2.1.take k ++ t.2.2.drop k)
  pure (t.1.zipWith Bool.xor t.2.1, read a * read b)

private def queryLevel (read : List Bool → ℚ) (ts : List KMTriplet) (i : ℕ) :
    FunctionOracleComp Unit (ℕ × BucketRows) :=
  (fun rows => (i, rows)) <$> ts.mapM (queryRow read (ts.length + 1) (i + 1))

private def queryData (read : List Bool → ℚ) (n d : ℕ) (ts : List KMTriplet) :
    FunctionOracleComp Unit BucketInput := do
  let base ← ts.mapM (queryRow read (ts.length + 1) 0)
  let levels ← (List.range n).reverse.mapM (queryLevel read ts)
  pure ⟨n, d, base, levels⟩

private noncomputable def listWith (read : List Bool → ℚ) (n d m : ℕ) :
    FunctionOracleComp Unit (List (List Bool)) := do
  let ts ← ProbOracleComp.sample (OracleComp.replicate m (sampleWords n))
  boundedBuckets <$> queryData read n d ts

private def readSign (w : List Bool) : ℚ := if w.headD false then -1 else 1

private theorem readSign_poly : ComputableInPolyTime readSign encBits encRat := by
  unfold readSign
  realize_ppt

/-- Goldreich–Levin on Boolean replies, with a specified number of independent triples. -/
noncomputable def listHeavy := listWith readSign

/-- Goldreich–Levin on rational replies. Read at most one more bit than the
number of triples, including on malformed replies. -/
noncomputable def listHeavyRat := listWith Decoder.rat.decode

variable {read : List Bool → ℚ}

private theorem isOraclePPTOn_queryRow (hr : ComputableInPolyTime read encBits encRat) :
    IsOraclePPTOn (encProd encUnary (encProd encUnary encWords)) (encProd encBits encRat)
      (fun p => queryRow read p.1 p.2.1 p.2.2) := by
  unfold queryRow encWords
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · exact IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  · apply IsOraclePPTOn.bind_with (middle := encBits)
    · exact IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
    · realize_ppt

private theorem isOraclePPTOn_queryLevel (hr : ComputableInPolyTime read encBits encRat) :
    IsOraclePPTOn (encProd (encList encWords) encUnary) (encProd encUnary encBucketRows)
      (fun p => queryLevel read p.1 p.2) := by
  unfold queryLevel
  apply IsOraclePPTOn.pair'
  · apply IsOraclePPTOn.mapMWith (item := encWords)
    · realize_ppt
    · apply (isOraclePPTOn_queryRow hr).preprocess
        (prepare := fun p : (List KMTriplet × ℕ) × KMTriplet => (p.1.1.length + 1, p.1.2 + 1, p.2))
      realize_ppt
  · realize_ppt

private theorem isOraclePPTOn_queryData (hr : ComputableInPolyTime read encBits encRat) :
    IsOraclePPTOn (encProd encSearchParams (encList encWords))
      encBucketInput (fun p => queryData read p.1.1 p.1.2.1 p.2) := by
  unfold queryData
  apply IsOraclePPTOn.bind_with (middle := encBucketRows)
  · apply IsOraclePPTOn.mapMWith (item := encWords)
    · realize_ppt
    · apply (isOraclePPTOn_queryRow hr).preprocess
        (prepare := fun p : ((ℕ × ℕ × ℕ) × List KMTriplet) × KMTriplet =>
          (p.1.2.length + 1, 0, p.2))
      realize_ppt
  · apply IsOraclePPTOn.bind_with (middle := encList (encProd encUnary encBucketRows))
    · apply IsOraclePPTOn.mapMWith (item := encUnary)
      · realize_ppt
      · apply (isOraclePPTOn_queryLevel hr).preprocess
          (prepare := fun p : (((ℕ × ℕ × ℕ) × List KMTriplet) × BucketRows) × ℕ =>
            (p.1.1.2, p.2))
        realize_ppt
    · realize_ppt

private theorem isOraclePPTOn_listWith (hr : ComputableInPolyTime read encBits encRat) :
    IsOraclePPTOn encSearchParams (encList encBits)
      (fun p => listWith read p.1 p.2.1 p.2.2) := by
  unfold listWith
  apply IsOraclePPTOn.bind_with (middle := encList encWords)
  · unfold encWords
    realize_ppt [sampleWords]
  · exact (isOraclePPTOn_queryData hr).map computableInPolyTime_boundedBuckets

/-- Polynomial time including sampling and query processing on unary parameters. -/
theorem isOraclePPTOn_listHeavy :
    IsOraclePPTOn encSearchParams (encList encBits)
      (fun p => listHeavy p.1 p.2.1 p.2.2) :=
  isOraclePPTOn_listWith readSign_poly

/-- The same polynomial guarantee with rational decoding, including the cost of
reading the reply prefixes, multiplying, adding and comparing rationals. -/
theorem isOraclePPTOn_listHeavyRat :
    IsOraclePPTOn encSearchParams (encList encBits)
      (fun p => listHeavyRat p.1 p.2.1 p.2.2) :=
  isOraclePPTOn_listWith Decoder.rat.computableInPolyTime

variable {n m d : ℕ}

/-- Convert one mathematical triple to three binary words. -/
@[expose] def tripleWords : KMTriple (Fin n) → KMTriplet :=
  Prod.map List.ofFn (Prod.map List.ofFn List.ofFn)

/-- The sampler realizes the uniform triple distribution. -/
theorem eval_sampleWords (n : ℕ) :
    ProbComp.eval (sampleWords n) =
      (PMF.uniformOfFintype (KMTriple (Fin n))).map tripleWords := by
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

private def reply (o : BitString n → List Bool) (req : Unit × List Bool) : ProbComp (List Bool) :=
  pure (o (ofList n req.2))

/-- Rational membership queries return the canonical binary encoding of the value. -/
@[expose] def rationalOracle (f : BitString n → ℚ) (req : Unit × List Bool) :
    ProbComp (List Bool) :=
  pure (encRat (f (ofList n req.2)))

/-- Interpret Boolean membership labels as rational signs. -/
@[expose] def rationalSigns (f : BooleanFunction n) (x : BitString n) : ℚ :=
  if f x then -1 else 1

@[simp] theorem cast_rationalSigns (f : BooleanFunction n) (x : BitString n) :
    (rationalSigns f x : ℝ) = signVal (f x) := by
  unfold rationalSigns
  cases f x <;> simp

private theorem run_rows {o : BitString n → List Bool} {f : BitString n → ℚ}
    (hr : ∀ x, read ((o x).take (m + 1)) = f x) (ω : Fin m → KMTriple (Fin n)) {k : ℕ}
    (hk : k ≤ n) :
    ((List.ofFn fun j => tripleWords (ω j)).mapM (queryRow read (m + 1) k)).run (reply o) =
      pure (bucketRows f ω (searchOrder n k).toFinset) := by
  simp only [ProbOracleComp.run_mapM, queryRow, ProbOracleComp.run_map,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, reply,
    ProbOracleComp.run_pure, map_pure, pure_bind, List.mapM_pure, List.map_ofFn,
    Function.comp_def, tripleWords, Prod.map, splice _ _ hk, ofList_ofFn, hr]
  rfl

private theorem run_levels {o : BitString n → List Bool} {f : BitString n → ℚ}
    (hr : ∀ x, read ((o x).take (m + 1)) = f x) (ω : Fin m → KMTriple (Fin n)) {k : ℕ}
    (hk : k ≤ n) :
    ((List.range k).reverse.mapM (queryLevel read (List.ofFn fun j => tripleWords (ω j)))).run
      (reply o) = pure (bucketSchedule f ω (searchOrder n k)) := by
  induction k with
  | zero => simp [searchOrder, bucketSchedule, ProbOracleComp.run_pure]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.mapM_cons]
    simp only [ProbOracleComp.run_bind, queryLevel, ProbOracleComp.run_map, List.length_ofFn,
      run_rows hr ω hk,
      ProbOracleComp.run_pure, map_pure, pure_bind, ih (by omega), searchOrder_succ hk,
      bucketSchedule, List.toFinset_cons]

private theorem run_queryData {o : BitString n → List Bool} {f : BitString n → ℚ}
    (hr : ∀ x, read ((o x).take (m + 1)) = f x) (d : ℕ) (ω : Fin m → KMTriple (Fin n)) :
    (queryData read n d (List.ofFn fun j => tripleWords (ω j))).run (reply o) =
      pure (bucketInput f ω d (List.finRange n).reverse) := by
  simp only [queryData, ProbOracleComp.run_bind, List.length_ofFn, run_rows hr _ (Nat.zero_le _),
    run_levels hr _ le_rfl, ProbOracleComp.run_pure, pure_bind]
  simp [searchOrder, bucketInput,
    List.take_of_length_le (show (List.finRange n).length ≤ n by simp)]

/-- Exact output law on a membership oracle, including the joint distribution of all
levels with their shared random source. -/
private theorem eval_listWith {o : BitString n → List Bool} {f : BitString n → ℚ}
    (hr : ∀ x, read ((o x).take (m + 1)) = f x) (d : ℕ) :
    ProbComp.eval ((listWith read n d m).run (reply o)) =
      (PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).map
        (fun ω => boundedBuckets (bucketInput f ω d (List.finRange n).reverse)) := by
  rw [listWith, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ProbComp.eval_replicate_of_uniform m _ _ (eval_sampleWords n)]
  simp only [PMF.bind_map, Function.comp_def, ProbOracleComp.run_map, run_queryData hr,
    map_pure, ProbComp.eval_pure]
  rfl

private theorem readSign_correct (f : BooleanFunction n) (m : ℕ) (x : BitString n) :
    readSign ([f x].take (m + 1)) = rationalSigns f x := rfl

/-- Exact output law for Boolean replies. -/
theorem eval_listHeavy (f : BooleanFunction n) (d m : ℕ) :
    ProbComp.eval ((listHeavy n d m).run (membershipOracle f)) =
      (PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).map
        (fun ω => boundedBuckets (bucketInput (rationalSigns f) ω d (List.finRange n).reverse)) :=
  eval_listWith (o := fun x => [f x]) (readSign_correct f m) d

/-- Exact output law when the reply length fits the prefix budget. -/
theorem eval_listHeavyRat (f : BitString n → ℚ) (d : ℕ)
    (hs : ∀ x, (encRat (f x)).length ≤ m + 1) :
    ProbComp.eval ((listHeavyRat n d m).run (rationalOracle f)) =
      (PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).map
        (fun ω => boundedBuckets (bucketInput f ω d (List.finRange n).reverse)) :=
  eval_listWith (o := fun x => encRat (f x)) (read := Decoder.rat.decode)
    (fun x => by rw [List.take_of_length_le (hs x), Decoder.rat.decode_enc]) d

private def labelFirst (t : KMTriplet) : FunctionOracleComp Unit (List Bool × Bool) := do
  let a ← List.take 1 <$> ProbOracleComp.query ((), t.1)
  pure (t.1, a.headD false)

/-- Run the same search and retain the first point of each triple with its label
for empirical estimation on the selected masks. -/
noncomputable def querySpectrum (n d m : ℕ) :
    FunctionOracleComp Unit (List (List Bool) × List (List Bool × Bool)) := do
  let ts ← ProbOracleComp.sample (OracleComp.replicate m (sampleWords n))
  let masks ← boundedBuckets <$> queryData readSign n d ts
  let rows ← ts.mapM labelFirst
  pure (masks, rows)

/-- The additional batch of membership queries preserves the polynomial clock. -/
theorem isOraclePPTOn_querySpectrum :
    IsOraclePPTOn encSearchParams
      (encProd (encList encBits) (encList (encProd encBits encBool)))
      (fun p => querySpectrum p.1 p.2.1 p.2.2) := by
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
    · exact (isOraclePPTOn_queryData readSign_poly).map computableInPolyTime_boundedBuckets
    · apply IsOraclePPTOn.bind_with (middle := (encList (encProd encBits encBool)))
      · apply IsOraclePPTOn.mapMWith (item := encWords)
        · realize_ppt
        · apply hl.preprocess (prepare := Prod.snd)
          realize_ppt
      · realize_ppt

/-- Joint law of the list and the labeled points, without an independence assumption. -/
theorem eval_querySpectrum (f : BooleanFunction n) (d m : ℕ) :
    ProbComp.eval ((querySpectrum n d m).run (membershipOracle f)) =
      (PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).map fun ω =>
        (boundedBuckets (bucketInput (rationalSigns f) ω d (List.finRange n).reverse),
          List.ofFn fun j => (List.ofFn (ω j).1, f (ω j).1)) := by
  rw [querySpectrum, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ProbComp.eval_replicate_of_uniform m _ _ (eval_sampleWords n)]
  have hdata (ω : Fin m → KMTriple (Fin n)) :
      (queryData readSign n d (List.ofFn fun j => tripleWords (ω j))).run (membershipOracle f) =
        pure (bucketInput (rationalSigns f) ω d (List.finRange n).reverse) :=
    run_queryData (o := fun x => [f x]) (readSign_correct f m) d ω
  simp only [PMF.bind_map, Function.comp_def, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    hdata, map_pure, pure_bind, ProbOracleComp.run_mapM, labelFirst,
    ProbOracleComp.run_query, membershipOracle, ProbOracleComp.run_pure, List.mapM_pure,
    List.map_ofFn, ProbComp.eval_pure]
  simp only [tripleWords, Prod.map, ofList_ofFn]
  rfl

/-- A polynomial number of samples suffices for accuracy at every prefix and for
all individual coefficients. -/
theorem uniform_not_accurate_prefix_le {f : BitString n → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hd : 0 < d)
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
  refine uniform_not_accurate_le_of_log_on hf hθ (by norm_num) ?_
  rw [Fintype.card_fin, show 32 / √(4 / (d : ℝ)) ^ 4 = 2 * d ^ 2 by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    field_simp
    ring]
  refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
  calc
    _ = 44 * (d : ℝ) ^ 2 * (n + 2) := by ring
    _ ≤ m := by exact_mod_cast hm

private theorem search_failure_le (f : BitString n → ℚ) (hf : ∀ x, |(f x : ℝ)| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hd : d = ⌈8 / τ ^ 2⌉₊) (hm : 44 * d ^ 2 * (n + 2) ≤ m) :
    ((PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).map (fun ω =>
      boundedBuckets (bucketInput f ω d (List.finRange n).reverse))).toOuterMeasure
      {ws | ¬ IsHeavyList (fun x => f x) τ ws} ≤ ENNReal.ofReal (1 / 10) := by
  subst d
  have hd' : 0 < ⌈8 / τ ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rw [PMF.toOuterMeasure_map_apply]
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono ?_).trans
    (uniform_not_accurate_prefix_le hf hd' hm)
  intro ω h hω
  apply h
  refine isHeavyList_boundedBuckets (lt_of_lt_of_le (by positivity) hm) f hf hτ
    ?_ ?_ ω (l := (List.finRange n).reverse) ?_ hω.1
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  · have he := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one
      (show 0 ≤ 8 / τ ^ 2 by positivity)) (sq_pos_of_pos hτ)
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hτ))] at he
    nlinarith
  · ext i
    simp

/-- **Goldreich–Levin** [O'Donnell, §3.5, p. 83][ODonnell2014]. On the Boolean
membership oracle, the machine outputs every mask with coefficient magnitude at
least `τ`, only masks of magnitude above `τ/2`, and at most `4/τ²` masks, except
with probability at most `1/10`. -/
theorem listHeavy_failure_le (f : BooleanFunction n) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hd : d = ⌈8 / τ ^ 2⌉₊) (hm : 44 * d ^ 2 * (n + 2) ≤ m) :
    (ProbComp.eval ((listHeavy n d m).run (membershipOracle f))).toOuterMeasure
      {ws | ¬ IsHeavyList (fun x => signVal (f x)) τ ws} ≤ ENNReal.ofReal (1 / 10) := by
  rw [eval_listHeavy]
  simpa only [cast_rationalSigns] using
    search_failure_le (rationalSigns f) (by simp) hτ hτ' hd hm

/-- **Exercise 3.42** [O'Donnell, p. 90][ODonnell2014]. Bounded rational
targets satisfy both thresholds and the same list-size bound. With a polynomial
reply length bound B take m = max B (44 d² (n+2)). -/
theorem listHeavyRat_failure_le (f : BitString n → ℚ) (hf : ∀ x, |(f x : ℝ)| ≤ 1)
    (hs : ∀ x, (encRat (f x)).length ≤ m + 1) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hd : d = ⌈8 / τ ^ 2⌉₊) (hm : 44 * d ^ 2 * (n + 2) ≤ m) :
    (ProbComp.eval ((listHeavyRat n d m).run (rationalOracle f))).toOuterMeasure
      {ws | ¬ IsHeavyList (fun x => f x) τ ws} ≤ ENNReal.ofReal (1 / 10) := by
  rw [eval_listHeavyRat f d hs]
  exact search_failure_le f hf hτ hτ' hd hm

end Cslib.MachineLearning.UniformLearning

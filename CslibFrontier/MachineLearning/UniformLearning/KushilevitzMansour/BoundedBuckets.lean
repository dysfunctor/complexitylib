/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.GoldreichLevin
public import CslibFrontier.Foundations.Data.BitString.Support
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A bounded implementation of the Fourier bucket search

Each level supplies the products of pairs of membership replies together with
the differences of the two random words. A single dot product evaluates the
two character factors. Capping every level keeps space polynomial even on
bad samples.

## Main definitions

* `boundedBuckets` splits and filters the list of active masks.
* `IsHeavyList` specifies the two coefficient thresholds and output size.

## Main results

* `computableInPolyTime_boundedBuckets` bounds the running time on all inputs.
* `isHeavyList_boundedBuckets` proves correctness on accurate estimates.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.5, pp. 83–85.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset Turing.MultiTapeTM

/-- Words paired with products of replies, in the sign convention. -/
abbrev BucketRows := List (List Bool × ℚ)

/-- A dimension, inverse weight parameter, initial rows and split schedule. -/
structure BucketInput where
  /-- Width of every candidate mask. -/
  width : ℕ
  /-- Maximum number of retained masks and denominator of the cutoff. -/
  cap : ℕ
  /-- Observations for the empty set of coordinates. -/
  base : BucketRows
  /-- Coordinate indices and corresponding observations, processed last to first. -/
  levels : List (ℕ × BucketRows)

/-- Frame the words and rational labels independently. -/
abbrev encBucketRows := encList (encProd encBits encRat)

/-- The dimension, threshold parameter and split indices are unary. -/
enc_structure encBucketInput : BucketInput where
  width : encUnary, cap : encUnary, base : encBucketRows,
  levels : (encList (encProd encUnary encBucketRows))

/-- Test whether the mean signed vote is at least `4/d`, using exact rationals. -/
def keepBucket (d : ℕ) (rows : BucketRows) (w : List Bool) : Bool :=
  decide (4 * (rows.length : ℚ) ≤ (d : ℚ) *
    (rows.map fun r => if listDot r.1 w then -r.2 else r.2).sum)

private def splitBuckets (d : ℕ) (ws : List (List Bool)) (a : ℕ × BucketRows) :
    List (List Bool) :=
  (((ws ++ ws.map fun w => w.set a.1 true).dedup).filter (keepBucket d a.2)).take d

/-- Run the splits last to first, matching the order of `bucketSearch`. -/
def boundedBuckets (p : BucketInput) : List (List Bool) :=
  p.levels.reverse.foldl (splitBuckets p.cap)
    ([List.replicate p.width false].filter (keepBucket p.cap p.base))

open ComputableInPolyTime in
@[local fun_prop] private theorem keepBucket_poly {α : Type} {e : α ↪ List Bool}
    {d : α → ℕ} {r : α → BucketRows} {w : α → List Bool}
    (hd : ComputableInPolyTime d e encUnary) (hr : ComputableInPolyTime r e encBucketRows)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a => keepBucket (d a) (r a) (w a)) e encBool := by
  unfold keepBucket
  refine rat_le' (rat_mul' (const 4) (rat_natCast.comp (unary_to_binary.comp ?_)))
    (rat_mul' (rat_natCast.comp (unary_to_binary.comp hd)) (rat_sum.comp ?_))
  · polytime
  · unfold encBucketRows at hr
    polytime

/-- A polynomial-time multitape machine implements the capped search on arbitrary data. -/
theorem computableInPolyTime_boundedBuckets :
    ComputableInPolyTime boundedBuckets encBucketInput (encList encBits) := by
  have hs : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool)) × ℕ × BucketRows => splitBuckets p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encBits)) (encProd encUnary encBucketRows))
      (encList encBits) := by
    unfold splitBuckets
    simp_rw [List.set_eq_take_append_cons_drop]
    polytime
  have hsize : ComputableInPolyTime (fun p : BucketInput =>
      (p.cap + 1) * (2 * p.width + 1)) encBucketInput encUnary := by
    polytime
  refine ComputableInPolyTime.foldlWith_inv (step := splitBuckets) (par := fun p => p.cap)
    (list := fun p => p.levels.reverse)
    (init := fun p => [List.replicate p.width false].filter (keepBucket p.cap p.base))
    (by polytime) (by polytime)
    (by polytime) hs
    (fun p ws => ws.length ≤ p.cap + 1 ∧ ∀ w ∈ ws, w.length = p.width)
    ?_ ?_ hsize.polyBounded ?_
  · intro p
    exact ⟨List.length_filter_le _ _ |>.trans (by simp), by simp⟩
  · intro p ws a _ hw
    refine ⟨(List.length_take_le _ _).trans (Nat.le_succ _), ?_⟩
    intro w h
    have hv := List.mem_dedup.mp (List.mem_filter.mp (List.mem_of_mem_take h)).1
    rcases List.mem_append.mp hv with h' | h'
    · exact hw.2 _ h'
    obtain ⟨v, hvw, rfl⟩ := List.mem_map.mp h'
    simpa using hw.2 v hvw
  · intro p ws hw
    rw [length_encList_of_forall encBits ws (k := p.width) (by simpa using hw.2)]
    exact Nat.mul_le_mul_right _ hw.1

variable {n m d : ℕ}

/-- Package the two membership replies at a level with the difference of the random words. -/
@[expose] def bucketRows (f : BitString n → ℚ) (ω : Fin m → KMTriple (Fin n))
    (J : Finset (Fin n)) : BucketRows :=
  List.ofFn fun j =>
    let (x, y, z) := ω j
    ((List.ofFn x).zipWith Bool.xor (List.ofFn y), f (J.piecewise x z) * f (J.piecewise y z))

private theorem signVal_dot_indicatorList (x : BitString n) (S : Finset (Fin n)) :
    signVal (listDot (List.ofFn x) (indicatorList S)) = chi ℝ S x := by
  rw [indicatorList, listDot_ofFn, dotProduct_eq_parityOn, chi_eq_signVal_parityOn]
  simp

/-- The rational test on a mask implements the comparison with the real estimator exactly. -/
theorem keepBucket_iff (hd : 0 < d) (hm : 0 < m) (f : BitString n → ℚ)
    (ω : Fin m → KMTriple (Fin n)) (J S : Finset (Fin n)) :
    keepBucket d (bucketRows f ω J) (indicatorList S) = true ↔
      4 / (d : ℝ) ≤ bucketMean (fun x => f x) ω J S := by
  let vote := fun r : List Bool × ℚ => if listDot r.1 (indicatorList S) then -r.2 else r.2
  let row := fun j =>
    let (x, y, z) := ω j
    ((List.ofFn x).zipWith Bool.xor (List.ofFn y), f (J.piecewise x z) * f (J.piecewise y z))
  have hv (r : List Bool × ℚ) :
      (vote r : ℝ) = r.2 * signVal (listDot r.1 (indicatorList S)) := by
    unfold vote
    cases listDot r.1 (indicatorList S) <;> simp
  change decide (4 * ((List.ofFn row).length : ℚ) ≤ (d : ℚ) *
    ((List.ofFn row).map vote).sum) = _ ↔ _
  rw [decide_eq_true_eq, List.length_ofFn, List.map_ofFn, List.sum_ofFn,
    ← Rat.cast_le (K := ℝ), bucketMean,
    div_le_div_iff₀ (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hm), mul_comm _ (d : ℝ)]
  push_cast
  refine iff_of_eq (congrArg (fun a : ℝ => (4 : ℝ) * m ≤ d * a) ?_)
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, hv, row, Rat.cast_mul,
    listDot_zipWith_xor (v := List.ofFn (ω j).1) (w := List.ofFn (ω j).2.1) (by simp),
    Bool.add_eq_xor, signVal_xor, signVal_dot_indicatorList]
  ring

/-- Supply the rows for each split in the order of the search list. -/
@[expose] def bucketSchedule (f : BitString n → ℚ) (ω : Fin m → KMTriple (Fin n)) :
    List (Fin n) → List (ℕ × BucketRows)
  | [] => []
  | i :: l => (i.val, bucketRows f ω (insert i l.toFinset)) :: bucketSchedule f ω l

/-- The full input to the deterministic search, obtained by querying a given sample. -/
@[expose] def bucketInput (f : BitString n → ℚ) (ω : Fin m → KMTriple (Fin n)) (d : ℕ)
    (l : List (Fin n)) : BucketInput :=
  ⟨n, d, bucketRows f ω ∅, bucketSchedule f ω l⟩

private theorem perm_filter_masks {ws : List (List Bool)} {T : Finset (Finset (Fin n))}
    (hn : ws.Nodup) (h : ∀ w, w ∈ ws ↔ ∃ S ∈ T, indicatorList S = w)
    {p : List Bool → Bool} {q : Finset (Fin n) → Prop} [DecidablePred q]
    (hp : ∀ S, p (indicatorList S) = true ↔ q S) :
    (ws.filter p).Perm ((T.filter q).toList.map indicatorList) := by
  refine (List.perm_ext_iff_of_nodup (hn.filter _)
    ((nodup_toList _).map indicatorList_injective)).mpr fun w => ?_
  simp only [List.mem_filter, h, List.mem_map, mem_toList, mem_filter]
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, hs⟩
    exact ⟨S, ⟨hS, (hp _).mp hs⟩, rfl⟩
  · rintro ⟨S, ⟨hS, hs⟩, rfl⟩
    exact ⟨⟨S, hS, rfl⟩, (hp _).mpr hs⟩

private theorem mem_split_masks {ws : List (List Bool)} {T : Finset (Finset (Fin n))}
    (h : ws.Perm (T.toList.map indicatorList)) (i : Fin n) (w : List Bool) :
    w ∈ (ws ++ ws.map fun v => v.set i.val true).dedup ↔
      ∃ S ∈ T ∪ T.image (insert i), indicatorList S = w := by
  simp only [List.mem_dedup, List.mem_append, List.mem_map, h.mem_iff, mem_toList, mem_union,
    mem_image]
  constructor
  · rintro (⟨S, hS, rfl⟩ | ⟨v, ⟨S, hS, rfl⟩, rfl⟩)
    · exact ⟨S, Or.inl hS, rfl⟩
    · exact ⟨insert i S, Or.inr ⟨S, hS, rfl⟩, indicatorList_insert S i⟩
  · rintro ⟨S, hS | ⟨U, hU, rfl⟩, rfl⟩
    · exact Or.inl ⟨S, hS, rfl⟩
    · exact Or.inr ⟨_, ⟨U, hU, rfl⟩, (indicatorList_insert U i).symm⟩

/-- On accurate samples the cap never discards a surviving bucket. Each surviving
mask occurs exactly once in the machine's output, for every coordinate order. -/
theorem boundedBuckets_perm (hd : 0 < d) (hm : 0 < m) (f : BitString n → ℚ)
    (hf : ∀ x, |(f x : ℝ)| ≤ 1)
    (ω : Fin m → KMTriple (Fin n)) (l : List (Fin n))
    (hω : ∀ J ∈ searchLevels l, ∀ S,
      |bucketMean (fun x => f x) ω J S - bucketWeight (fun x => (f x : ℝ)) J S| < 2 / (d : ℝ)) :
    (boundedBuckets (bucketInput f ω d l)).Perm
      ((bucketSearch (bucketMean (fun x => f x) ω) (4 / (d : ℝ)) l).toList.map indicatorList) := by
  induction l with
  | nil =>
    rw [bucketSearch]
    apply perm_filter_masks (ws := [List.replicate n false]) (by simp) _
      (keepBucket_iff hd hm f ω ∅)
    intro w
    simp [indicatorList, List.ofFn_const, eq_comm]
  | cons i l ih =>
    have hp := ih fun J hJ => hω J (by simp [searchLevels, hJ])
    have hcard := mul_card_bucketSearch_le_one hf (θ := √(8 / (d : ℝ)))
      (bucketMean (fun x => f x) ω) (i :: l) (by
        rw [Real.sq_sqrt (by positivity), show 8 / (d : ℝ) / 4 = 2 / d by ring]
        exact hω _ (toFinset_mem_searchLevels _))
    rw [Real.sq_sqrt (by positivity), show 8 / (d : ℝ) / 2 = 4 / d by ring,
      show 8 / (d : ℝ) / 4 = 2 / d by ring, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity), one_mul] at hcard
    have hlen : #(bucketSearch (bucketMean (fun x => f x) ω) (4 / (d : ℝ)) (i :: l)) ≤ d := by
      exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (by exact_mod_cast hcard)
    rw [bucketSearch] at hlen ⊢
    have hs := perm_filter_masks (List.nodup_dedup _) (mem_split_masks hp i)
      (keepBucket_iff hd hm f ω (insert i l.toFinset))
    have he := hs.length_eq
    rw [List.length_map, length_toList] at he
    simp only [boundedBuckets, bucketInput, bucketSchedule, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rw [← List.take_of_length_le (he.trans_le hlen)] at hs
    exact hs

/-- A duplicate-free list of masks with the two Goldreich–Levin guarantees and
the Parseval size bound. -/
@[expose] def IsHeavyList (f : BitString n → ℝ) (τ : ℝ) (ws : List (List Bool)) : Prop :=
  ∃ T : Finset (Finset (Fin n)), ws.Perm (T.toList.map indicatorList) ∧
    (∀ S, τ ≤ |fourierCoeff f S| → S ∈ T) ∧
    (∀ S ∈ T, τ / 2 < |fourierCoeff f S|) ∧
    τ ^ 2 / 4 * #T ≤ 1

/-- The integer parameter can be rounded up from `8/τ²` for `0 < τ ≤ 1`.
The slack in the estimates absorbs rounding and preserves the strict lower cutoff. -/
theorem isHeavyList_boundedBuckets (hm : 0 < m) (f : BitString n → ℚ)
    (hf : ∀ x, |(f x : ℝ)| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (hlo : 8 ≤ τ ^ 2 * d) (hhi : τ ^ 2 * d ≤ 9)
    (ω : Fin m → KMTriple (Fin n)) {l : List (Fin n)} (hl : l.toFinset = univ)
    (hω : ∀ J ∈ searchLevels l, ∀ S,
      |bucketMean (fun x => f x) ω J S - bucketWeight (fun x => (f x : ℝ)) J S| < 1 / (d : ℝ)) :
    IsHeavyList (fun x => f x) τ (boundedBuckets (bucketInput f ω d l)) := by
  let F := fun x => (f x : ℝ)
  let T := bucketSearch (bucketMean (fun x => f x) ω) (4 / (d : ℝ)) l
  have hd : 0 < d := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at hlo
  have ht (S) (hs : S ∈ T) : τ ^ 2 / 4 < fourierCoeff F S ^ 2 := by
    have hb := le_of_mem_bucketSearch hs
    have ha := (abs_lt.mp (hω _ (toFinset_mem_searchLevels _) S)).2
    rw [hl] at hb ha
    rw [bucketWeight_univ] at ha
    dsimp only [F]
    have hbnd : τ ^ 2 / 4 ≤ 4 / (d : ℝ) - 1 / d := by
      field_simp
      linarith
    linarith
  refine ⟨T, boundedBuckets_perm hd hm f hf ω l fun J hJ S =>
    (hω J hJ S).trans (by gcongr; norm_num), ?_, ?_, ?_⟩
  · intro S hS
    have hs : τ ^ 2 ≤ fourierCoeff F S ^ 2 := by rwa [sq_le_sq, abs_of_pos hτ]
    have h := inter_mem_bucketSearch (l := l) (U := S) (est := bucketMean (fun x => f x) ω)
        (τ := 4 / (d : ℝ)) fun J hJ => by
      have ha := (abs_lt.mp (hω J hJ (S ∩ J))).1
      dsimp only [F] at hs
      have hbnd : 4 / (d : ℝ) + 1 / d ≤ τ ^ 2 := by
        field_simp
        linarith
      linarith [sq_fourierCoeff_le_bucketWeight (fun x => (f x : ℝ)) J S]
    rwa [hl, inter_univ] at h
  · intro S hS
    rw [← abs_of_pos (half_pos hτ), ← sq_lt_sq]
    simpa only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using ht S hS
  · calc
      _ = ∑ _S ∈ T, τ ^ 2 / 4 := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ T, fourierCoeff F S ^ 2 := sum_le_sum fun S hS => (ht S hS).le
      _ ≤ ∑ S, fourierCoeff F S ^ 2 := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ 1 := sum_fourierCoeff_sq_le_one_of_abs_le_one hf _

end Cslib.MachineLearning.UniformLearning

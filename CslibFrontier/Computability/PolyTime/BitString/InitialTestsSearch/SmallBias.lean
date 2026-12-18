/-
Copyright (c) 2026 Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BitString.InitialTestsSearch.Core
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Probability.SmallBias
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Probability.SmallBias.Random
import CslibFrontier.Tactic.PolyTime

/-!
# Small-bias shift and local-code distance checkers and sequential searchers

Executable streaming `IndexFold.run` checkers and sequential searchers layered on
`CslibFrontier/Computability/PolyTime/BitString/InitialTestsSearch/Core.lean` for Lemma 6.1 of
[OpenAI2026ETH] (§6.1, pp. 40–42):

* **Small-bias shift checker and searcher** (`checkSmallBiasShifts`, `findSmallBiasShifts`): checks
  `|d - 2 * odd(b)| * maxBiasDen ≤ maxBiasNum * d` across all nonzero masks `b ∈ {0, 1} ^ ell`,
  and searches sequentially over `d × ell` binary matrices (`checkSmallBiasShifts_eq_true_iff`,
  `isSmallBias_findSmallBiasShifts`, `findSmallBiasShifts_computableInO`).
* **Local-code distance checker and searcher** (`checkLocalCodeDistance`, `findLocalCheckMatrix`):
  checks that every nonzero kernel word of a `c × d` check matrix has Hamming weight at least
  `minDist`, and searches sequentially over `c × d` binary matrices
  (`checkLocalCodeDistance_eq_true_iff`, `weight_le_of_findLocalCheckMatrix`,
  `findLocalCheckMatrix_computableInO`).

## Main definitions

* `Cslib.Complexity.InitialTestsSearch.BiasHdr`, `BiasQ`, `encBiasHdr`, `encBiasQ`.
* `Cslib.Complexity.InitialTestsSearch.LocalHdr`, `LocalQ`, `encLocalCodeParams`, `encLocalHdr`,
  `encLocalQ`.
* `Cslib.Complexity.InitialTestsSearch.checkSmallBiasShifts`, `checkLocalCodeDistance`,
  `findSmallBiasShifts`, `findLocalCheckMatrix`.

## Main results

* `Cslib.Complexity.InitialTestsSearch.checkSmallBiasShifts_eq_true_iff`,
  `checkSmallBiasShifts_computableInO`, `checkSmallBiasShifts_polyTime`,
  `checkSmallBiasShifts_polyTime_of_two_pow_le`.
* `Cslib.Complexity.InitialTestsSearch.checkLocalCodeDistance_eq_true_iff`,
  `checkLocalCodeDistance_computableInO`.
* `Cslib.Complexity.InitialTestsSearch.isSmallBias_findSmallBiasShifts`,
  `findSmallBiasShifts_cert`, `findSmallBiasShifts_computableInO`.
* `Cslib.Complexity.InitialTestsSearch.weight_le_of_findLocalCheckMatrix`,
  `findLocalCheckMatrix_cert`, `findLocalCheckMatrix_computableInO`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.1, Lemma 6.1
* [J. Naor, M. Naor, *Small-bias probability spaces*][NaorNaor1993]
-/

public section

namespace Cslib.Complexity.InitialTestsSearch

open Finset Cslib.BitString Cslib.GenericRAM Cslib.Probability.PMF Turing.MultiTapeTM
open ComputableInPolyTime

private theorem list_eq_ofFn_ofList {r c : ℕ} {M : List (List Bool)}
    (hlen : M.length = r) (hrows : ∀ row ∈ M, row.length = c) :
    M = List.ofFn fun i : Fin r => List.ofFn (ofList c (M.getD i.val [])) := by
  apply List.ext_getElem (by simp only [List.length_ofFn, hlen])
  intro i hi _
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, ofFn_ofList (hrows _ (List.getElem_mem hi))]

private theorem ofList_getD_ofFn {r c : ℕ} (A : Fin r → BitString c) (i : Fin r) :
    ofList c ((List.ofFn fun k => List.ofFn (A k)).getD i.val []) = A i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.getD_some, ofList_ofFn]

/-! ### Small-bias shift checker -/

/-- Parameters `(ell, d, maxBiasNum, maxBiasDen)` for small-bias shift checking and search. -/
structure BiasHdr where
  /-- Bit length of each shift row (encoded in unary). -/
  ell : ℕ
  /-- Number of shift rows (encoded in unary). -/
  d : ℕ
  /-- Numerator of the bias bound (encoded in binary). -/
  maxBiasNum : ℕ
  /-- Denominator of the bias bound (encoded in binary). -/
  maxBiasDen : ℕ

/-- Query `(hdr, shifts)` for `checkSmallBiasShifts`. -/
structure BiasQ where
  /-- Small-bias shift parameters. -/
  hdr : BiasHdr
  /-- Candidate shift rows. -/
  shifts : List (List Bool)

/-- Encoding of `BiasHdr` matching `encProd encUnary (encProd encUnary (encProd encNat encNat))`.
-/
enc_structure encBiasHdr : BiasHdr where
  ell : encUnary, d : encUnary, maxBiasNum : encNat, maxBiasDen : encNat

/-- Encoding of `BiasQ` matching `encProd encBiasHdr (encList encBits)`. -/
enc_structure encBiasQ : BiasQ where
  hdr : encBiasHdr, shifts : (encList encBits)

/-- Streaming small-bias shift checker ([OpenAI2026ETH], Lemma 6.1, eq. (6.2)): checks that
`shifts` has `d` rows of length `ell` and `|d - 2 * odd(b)| * maxBiasDen ≤ maxBiasNum * d` on all
nonzero masks `b ∈ {0, 1} ^ ell \ {0}`, returning `false` on any shape or bias violation. -/
@[expose] def checkSmallBiasShifts (ell d maxBiasNum maxBiasDen : ℕ)
    (shifts : List (List Bool)) : Bool :=
  allPositiveIndices ell (⟨⟨ell, d, maxBiasNum, maxBiasDen⟩, shifts⟩ : BiasQ)
    ((shifts.length == d) && shifts.all (fun row => row.length == ell))
    (fun q idx =>
      let odd := q.shifts.countP fun row => listDot row (lowBits q.hdr.ell idx)
      let diff := (q.hdr.d - 2 * odd) + (2 * odd - q.hdr.d)
      decide (diff * q.hdr.maxBiasDen ≤ q.hdr.maxBiasNum * q.hdr.d))

/-- Exact characterization of `checkSmallBiasShifts` for `d ≥ 1` and `0 < maxBiasDen`. -/
theorem checkSmallBiasShifts_eq_true_iff {ell d maxBiasNum maxBiasDen : ℕ} [NeZero d]
    (hden : 0 < maxBiasDen) (shifts : List (List Bool)) :
    checkSmallBiasShifts ell d maxBiasNum maxBiasDen shifts = true ↔
      shifts.length = d ∧ (∀ row ∈ shifts, row.length = ell) ∧
        IsSmallBias ((maxBiasNum : ℝ) / maxBiasDen)
          ((uniformOfFintype (Fin d)).map fun j => ofList ell (shifts.getD j.val [])) := by
  have hd : 0 < d := NeZero.pos d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdenR : (0 : ℝ) < maxBiasDen := by exact_mod_cast hden
  unfold checkSmallBiasShifts
  rw [allPositiveIndices_lowBits_eq_true_iff (fun q : BiasQ => q.hdr.ell)
    ⟨⟨ell, d, maxBiasNum, maxBiasDen⟩, shifts⟩ _
    (fun q bits =>
      let odd := q.shifts.countP (fun row => listDot row bits)
      let diff := (q.hdr.d - 2 * odd) + (2 * odd - q.hdr.d)
      decide (diff * q.hdr.maxBiasDen ≤ q.hdr.maxBiasNum * q.hdr.d))]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  set s : Fin d → Fin ell → Bool := fun j => ofList ell (shifts.getD j.val [])
  have hodd_eq (hlen : shifts.length = d) (hrows : ∀ row ∈ shifts, row.length = ell)
      (b : BitString ell) : shifts.countP (fun row => listDot row (List.ofFn b)) =
        #{j : Fin d | parityOn {i : Fin ell | b i = true} (s j) = true} := by
    nth_rw 1 [list_eq_ofFn_ofList hlen hrows]
    rw [List.countP_ofFn]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rw [listDot_ofFn, dotProduct_eq_parityOn]
  have hbias_iff (S : Finset (Fin ell)) :
      ((d - 2 * #{j : Fin d | parityOn S (s j) = true}) +
        (2 * #{j : Fin d | parityOn S (s j) = true} - d)) * maxBiasDen ≤ maxBiasNum * d ↔
        |bias ((uniformOfFintype (Fin d)).map s) S| ≤ (maxBiasNum : ℝ) / maxBiasDen := by
    have hcast (a b : ℕ) : (((a - b) + (b - a) : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
      rcases le_total a b with h | h <;>
        simp only [Nat.sub_eq_zero_of_le h, zero_add, add_zero, Nat.cast_sub h]
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      · exact (abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))).symm
    rw [← @Nat.cast_le ℝ, Nat.cast_mul, Nat.cast_mul, hcast, Nat.cast_mul,
      Nat.cast_ofNat, ← sum_chi_eq S s, bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card,
      Fintype.card_fin, abs_div, abs_of_pos hdR, div_le_div_iff₀ hdR hdenR]
  refine ⟨fun ⟨⟨hlen, hrows⟩, hall⟩ => ⟨hlen, hrows, fun S hS => ?_⟩,
    fun ⟨hlen, hrows, hbias⟩ => ⟨⟨hlen, hrows⟩, fun b hb0 => ?_⟩⟩
  · let b : BitString ell := fun i => decide (i ∈ S)
    have hb0 : b ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hS
      intro h0
      have := congrFun h0 i₀
      simp only [b, hi₀, decide_true] at this
      exact Bool.false_ne_true this.symm
    have htest := hall b hb0
    have hS_eq : ({i : Fin ell | b i = true} : Finset (Fin ell)) = S := by
      ext i
      simp only [b, mem_filter, mem_univ, decide_eq_true_eq, true_and]
    rw [decide_eq_true_eq, hodd_eq hlen hrows b, hS_eq] at htest
    exact (hbias_iff S).1 htest
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb0
    rw [decide_eq_true_eq, hodd_eq hlen hrows b]
    exact (hbias_iff _).2 (hbias _ ⟨i₀, mem_filter.mpr ⟨mem_univ i₀,
      Bool.eq_true_of_not_eq_false hi₀⟩⟩)

private theorem checkSmallBiasShifts_cert_aux :
    ∃ c : NativeCertificate
        (fun q : BiasQ => checkSmallBiasShifts q.hdr.ell q.hdr.d q.hdr.maxBiasNum
          q.hdr.maxBiasDen q.shifts)
        encBiasQ encBool,
      c.FactorTimePolySpace (fun q => 2 ^ q.hdr.ell + 1) := by
  let testFn (q : BiasQ) (idx : ℕ) : Bool :=
    let odd := q.shifts.countP (fun row => listDot row (lowBits q.hdr.ell idx))
    let diff := (q.hdr.d - 2 * odd) + (2 * odd - q.hdr.d)
    decide (diff * q.hdr.maxBiasDen ≤ q.hdr.maxBiasNum * q.hdr.d)
  have htest : ComputableInPolyTime (fun p : BiasQ × ℕ => testFn p.1 p.2)
      (encProd encBiasQ encNat) encBool := by
    have := @binary_le'
    polytime [testFn]
  exact allPositiveIndices_cert (fun q => q.hdr.ell) id
    (fun q => (q.shifts.length == q.hdr.d) && q.shifts.all (fun row => row.length == q.hdr.ell))
    testFn (by polytime) (.of_eq fun _ => rfl) (by polytime) htest
    fun _ => rfl

/-- Native `ComputableInOWithOutput` certificate for `checkSmallBiasShifts`. -/
theorem checkSmallBiasShifts_computableInO :
    ∃ pT pS : ℕ → ℕ, Cslib.PolynomiallyBounded pT ∧ Cslib.PolynomiallyBounded pS ∧
      let encQ := encProd (encProd encUnary (encProd encUnary (encProd encNat encNat)))
        (encList encBits)
      ComputableInOWithOutput (fun ((ell, d, maxBiasNum, maxBiasDen), shifts) =>
          checkSmallBiasShifts ell d maxBiasNum maxBiasDen shifts) encQ encBool
        (fun q => let ((ell, _), _) := q; (2 ^ ell + 1) * pT (encQ q).length)
        (fun q => pS (encQ q).length) := by
  obtain ⟨_, h⟩ := checkSmallBiasShifts_cert_aux
  let encQ := encProd (encProd encUnary (encProd encUnary (encProd encNat encNat)))
    (encList encBits)
  obtain ⟨p, hp, hc⟩ := (h.comp_polyPre (enc := encQ)
    (f := fun ((ell, d, num, den), shifts) => (⟨⟨ell, d, num, den⟩, shifts⟩ : BiasQ))
    (.of_eq fun ((_, _, _, _), _) => rfl) fun _ => Nat.le_add_left 1 _).exists_poly_computableInO
  exact ⟨p, p, hp, hp, hc⟩

/-- Plain polynomial-time certificate for `checkSmallBiasShifts` when `2 ^ ell` is poly-bounded. -/
theorem checkSmallBiasShifts_polyTime {α : Type} {encIn : α ↪ List Bool}
    {ell d maxBiasNum maxBiasDen : α → ℕ} {shifts : α → List (List Bool)}
    (hell : ComputableInPolyTime ell encIn encUnary) (hd : ComputableInPolyTime d encIn encUnary)
    (hnum : ComputableInPolyTime maxBiasNum encIn encNat)
    (hden : ComputableInPolyTime maxBiasDen encIn encNat)
    (hshifts : ComputableInPolyTime shifts encIn (encList encBits))
    (hq : PolyBounded (fun a => (encIn a).length) (fun a => 2 ^ ell a)) :
    ComputableInPolyTime
      (fun a => checkSmallBiasShifts (ell a) (d a) (maxBiasNum a) (maxBiasDen a) (shifts a))
      encIn encBool := by
  obtain ⟨_, h⟩ := checkSmallBiasShifts_cert_aux
  exact (h.comp_polyPre (enc := encIn) (f := fun a =>
    (⟨⟨ell a, d a, maxBiasNum a, maxBiasDen a⟩, shifts a⟩ : BiasQ)) (by polytime) fun _ =>
      Nat.le_add_left 1 _).polyTime (hq.add (.const 1))

/-- Specialization of `checkSmallBiasShifts_polyTime` when `2 ^ ell ≤ 2 * m + 1`. -/
theorem checkSmallBiasShifts_polyTime_of_two_pow_le {α : Type} {encIn : α ↪ List Bool}
    {m ell d maxBiasNum maxBiasDen : α → ℕ} {shifts : α → List (List Bool)}
    (hm : ComputableInPolyTime m encIn encUnary) (hell : ComputableInPolyTime ell encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hnum : ComputableInPolyTime maxBiasNum encIn encNat)
    (hden : ComputableInPolyTime maxBiasDen encIn encNat)
    (hshifts : ComputableInPolyTime shifts encIn (encList encBits))
    (hle : ∀ a, 2 ^ ell a ≤ 2 * m a + 1) :
    ComputableInPolyTime
      (fun a => checkSmallBiasShifts (ell a) (d a) (maxBiasNum a) (maxBiasDen a) (shifts a))
      encIn encBool :=
  checkSmallBiasShifts_polyTime hell hd hnum hden hshifts
    ((((PolyBounded.const 2).mul (polyBounded hm)).add (.const 1)).mono hle)

/-! ### Local-code distance checker -/

/-- Parameters `(c, d, minDist)` of a local check matrix, all encoded in unary. -/
structure LocalHdr where
  /-- Row count `c`. -/
  c : ℕ
  /-- Row length `d`. -/
  d : ℕ
  /-- Minimum Hamming distance `minDist`. -/
  minDist : ℕ

/-- Query `(hdr, matrix)` for `checkLocalCodeDistance`. -/
structure LocalQ where
  /-- Local check-matrix parameters. -/
  hdr : LocalHdr
  /-- Candidate check-matrix rows. -/
  matrix : List (List Bool)

/-- Parameters `(c, d, minDist)` of a local check matrix, all in unary: the row count `c`, the row
length `d` and the required minimum distance `minDist`. The unary `c` is framed, then the unary `d`
is framed, then the unary `minDist` follows. -/
abbrev encLocalCodeParams : ℕ × ℕ × ℕ ↪ List Bool := encProd encUnary (encProd encUnary encUnary)

/-- Encoding of `LocalHdr` matching `encLocalCodeParams`. -/
enc_structure encLocalHdr : LocalHdr where
  c : encUnary, d : encUnary, minDist : encUnary

/-- Encoding of `LocalQ` matching `encProd encLocalHdr (encList encBits)`. -/
enc_structure encLocalQ : LocalQ where
  hdr : encLocalHdr, matrix : (encList encBits)

/-- Streaming local-code distance checker ([OpenAI2026ETH], Lemma 6.1) via `IndexFold.run`:
checks that `H0` has `c` rows of length `d` and every nonzero `w ∈ {0, 1} ^ d \ {0}` in its
`GF(2)` kernel has Hamming weight at least `minDist`, returning `false` on any violation. -/
@[expose] def checkLocalCodeDistance (c d minDist : ℕ) (H0 : List (List Bool)) : Bool :=
  allPositiveIndices d (⟨⟨c, d, minDist⟩, H0⟩ : LocalQ)
    ((H0.length == c) && H0.all (fun row => row.length == d))
    (fun q idx =>
      let w := lowBits q.hdr.d idx
      !(q.matrix.all fun row => !listDot row w) || decide (q.hdr.minDist ≤ w.count true))

/-- Exact characterization of `checkLocalCodeDistance`. -/
theorem checkLocalCodeDistance_eq_true_iff (c d minDist : ℕ) (H0 : List (List Bool)) :
    checkLocalCodeDistance c d minDist H0 = true ↔
      H0.length = c ∧ (∀ row ∈ H0, row.length = d) ∧
        ∀ w : Fin d → Bool, w ≠ 0 →
          (∀ i : Fin c, ofList d (H0.getD i.val []) ⬝ᵥ w = false) → minDist ≤ weight w := by
  unfold checkLocalCodeDistance
  rw [allPositiveIndices_lowBits_eq_true_iff (fun q : LocalQ => q.hdr.d)
    ⟨⟨c, d, minDist⟩, H0⟩ _
    (fun q w => !(q.matrix.all (fun row => !listDot row w)) ||
      decide (q.hdr.minDist ≤ w.count true))]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  have hker_iff (hlen : H0.length = c) (hrows : ∀ row ∈ H0, row.length = d) (w : BitString d) :
      H0.all (fun row => !listDot row (List.ofFn w)) = true ↔
        ∀ i : Fin c, ofList d (H0.getD i.val []) ⬝ᵥ w = false := by
    nth_rw 1 [list_eq_ofFn_ofList hlen hrows]
    simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      Bool.not_eq_true', listDot_ofFn]
  refine ⟨fun ⟨⟨hlen, hrows⟩, hall⟩ => ⟨hlen, hrows, fun w hw0 hker => ?_⟩,
    fun ⟨hlen, hrows, hdist⟩ => ⟨⟨hlen, hrows⟩, fun w hw0 => ?_⟩⟩
  · have htest := hall w hw0
    rw [(hker_iff hlen hrows w).2 hker] at htest
    simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq, count_true_ofFn] using htest
  · by_cases hkerList : H0.all (fun row => !listDot row (List.ofFn w)) = true
    · rw [hkerList, Bool.not_true, Bool.false_or, decide_eq_true_eq, count_true_ofFn]
      exact hdist w hw0 ((hker_iff hlen hrows w).1 hkerList)
    · rw [Bool.eq_false_iff.mpr hkerList]
      rfl

private theorem checkLocalCodeDistance_cert_aux :
    ∃ c : NativeCertificate
        (fun q : LocalQ => checkLocalCodeDistance q.hdr.c q.hdr.d q.hdr.minDist q.matrix)
        encLocalQ encBool,
      c.FactorTimePolySpace (fun q => 2 ^ q.hdr.d + 1) := by
  let testFn (q : LocalQ) (idx : ℕ) : Bool :=
    let w := lowBits q.hdr.d idx
    !(q.matrix.all (fun row => !listDot row w)) || decide (q.hdr.minDist ≤ w.count true)
  have htest : ComputableInPolyTime (fun p : LocalQ × ℕ => testFn p.1 p.2)
      (encProd encLocalQ encNat) encBool := by
    polytime [testFn]
  exact allPositiveIndices_cert (fun q => q.hdr.d) id
    (fun q => (q.matrix.length == q.hdr.c) && q.matrix.all (fun row => row.length == q.hdr.d))
    testFn (by polytime) (.of_eq fun _ => rfl) (by polytime) htest
    fun _ => rfl

/-- Native `ComputableInOWithOutput` certificate for `checkLocalCodeDistance`. -/
theorem checkLocalCodeDistance_computableInO :
    ∃ pT pS : ℕ → ℕ, Cslib.PolynomiallyBounded pT ∧ Cslib.PolynomiallyBounded pS ∧
      let encQ := encProd encLocalCodeParams (encList encBits)
      ComputableInOWithOutput (fun ((c, d, minDist), H0) =>
          checkLocalCodeDistance c d minDist H0) encQ encBool
        (fun q => let ((_, d, _), _) := q; (2 ^ d + 1) * pT (encQ q).length)
        (fun q => pS (encQ q).length) := by
  obtain ⟨_, h⟩ := checkLocalCodeDistance_cert_aux
  let encQ := encProd encLocalCodeParams (encList encBits)
  obtain ⟨p, hp, hc⟩ := (h.comp_polyPre (enc := encQ)
    (f := fun ((c, d, minDist), H0) => (⟨⟨c, d, minDist⟩, H0⟩ : LocalQ))
    (.of_eq fun ((_, _, _), _) => rfl) fun _ => Nat.le_add_left 1 _).exists_poly_computableInO
  exact ⟨p, p, hp, hp, hc⟩

/-! ### Sequential `IndexFold` searchers -/

/-- Sequential `IndexFold` search ([OpenAI2026ETH], Lemma 6.1) over `0 .. 2 ^ (d * ell) - 1`,
returning the first `d × ell` shift table passing `checkSmallBiasShifts`, or the total all-`false`
fallback `listRows d ell []` when no candidate passes. -/
@[expose] def findSmallBiasShifts (ell d maxBiasNum maxBiasDen : ℕ) : List (List Bool) :=
  searchMatrix (fun q : BiasHdr => q.d) (fun q => q.ell)
    (fun q => checkSmallBiasShifts q.ell q.d q.maxBiasNum q.maxBiasDen)
    ⟨ell, d, maxBiasNum, maxBiasDen⟩

/-- Soundness of `findSmallBiasShifts` for `d ≥ 1` and `0 < maxBiasDen` when a witness exists. -/
theorem isSmallBias_findSmallBiasShifts {ell d maxBiasNum maxBiasDen : ℕ} [NeZero d]
    (hden : 0 < maxBiasDen) (hex : ∃ s : Fin d → Fin ell → Bool,
      IsSmallBias ((maxBiasNum : ℝ) / maxBiasDen) ((uniformOfFintype (Fin d)).map s)) :
    let shifts := findSmallBiasShifts ell d maxBiasNum maxBiasDen
    checkSmallBiasShifts ell d maxBiasNum maxBiasDen shifts = true ∧
      shifts.length = d ∧ (∀ row ∈ shifts, row.length = ell) ∧
      IsSmallBias ((maxBiasNum : ℝ) / maxBiasDen)
        ((uniformOfFintype (Fin d)).map fun j => ofList ell (shifts.getD j.val [])) := by
  obtain ⟨s, hs⟩ := hex
  have hcheck : checkSmallBiasShifts ell d maxBiasNum maxBiasDen
      (findSmallBiasShifts ell d maxBiasNum maxBiasDen) = true := by
    apply searchMatrix_sound (fun q : BiasHdr => q.d) (fun q => q.ell)
      (fun q => checkSmallBiasShifts q.ell q.d q.maxBiasNum q.maxBiasDen)
      ⟨ell, d, maxBiasNum, maxBiasDen⟩
    refine ⟨s, (checkSmallBiasShifts_eq_true_iff hden _).2 ⟨List.length_ofFn, by
      simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, List.length_ofFn,
        implies_true], ?_⟩⟩
    convert hs using 2
    funext j
    exact ofList_getD_ofFn s j
  exact ⟨hcheck, (checkSmallBiasShifts_eq_true_iff hden _).1 hcheck⟩

/-- Compositional factor-time, polynomial-space certificate for `findSmallBiasShifts`. -/
theorem findSmallBiasShifts_cert {α : Type} {encIn : α ↪ List Bool}
    (ell d num den : α → ℕ) (hell : ComputableInPolyTime ell encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hnum : ComputableInPolyTime num encIn encNat)
    (hden : ComputableInPolyTime den encIn encNat) :
    ∃ c : NativeCertificate
        (fun a => findSmallBiasShifts (ell a) (d a) (num a) (den a)) encIn (encList encBits),
      c.FactorTimePolySpace (fun a => (2 ^ (d a * ell a) + 1) * (2 ^ ell a + 1)) := by
  obtain ⟨_, hCheck⟩ := checkSmallBiasShifts_cert_aux
  obtain ⟨_, h⟩ := searchMatrix_cert (wCheck := fun q : BiasHdr => q.ell)
    (qOf := fun a => (⟨ell a, d a, num a, den a⟩ : BiasHdr))
    (rowsOf := fun q : BiasHdr => q.d) (colsOf := fun q : BiasHdr => q.ell)
    (check := fun q : BiasHdr => checkSmallBiasShifts q.ell q.d q.maxBiasNum q.maxBiasDen)
    (by polytime) (by polytime) (by polytime)
    ⟨_, hCheck.comp_polyPre (enc := encProd encBiasHdr (encList encBits))
      (f := fun x : BiasHdr × List (List Bool) => (⟨x.1, x.2⟩ : BiasQ))
      (.of_eq fun _ => rfl) fun _ => Nat.le_add_left 1 _⟩
  exact ⟨_, h.congr fun _ => rfl⟩

/-- Native `ComputableInOWithOutput` certificate for `findSmallBiasShifts`. -/
theorem findSmallBiasShifts_computableInO :
    ∃ pT pS : ℕ → ℕ, Cslib.PolynomiallyBounded pT ∧ Cslib.PolynomiallyBounded pS ∧
      let encH := encProd encUnary (encProd encUnary (encProd encNat encNat))
      ComputableInOWithOutput
        (fun (ell, d, maxBiasNum, maxBiasDen) => findSmallBiasShifts ell d maxBiasNum maxBiasDen)
        encH (encList encBits)
        (fun p => let (ell, d, _, _) := p; (2 ^ (d * ell) + 1) * (2 ^ ell + 1) * pT (encH p).length)
        (fun p => pS (encH p).length) := by
  let encH := encProd encUnary (encProd encUnary (encProd encNat encNat))
  obtain ⟨_, h⟩ := findSmallBiasShifts_cert (encIn := encBiasHdr)
    BiasHdr.ell BiasHdr.d BiasHdr.maxBiasNum BiasHdr.maxBiasDen
    (encBiasHdr_ell_polyTime .id') (encBiasHdr_d_polyTime .id')
    (encBiasHdr_maxBiasNum_polyTime .id') (encBiasHdr_maxBiasDen_polyTime .id')
  obtain ⟨p, hp, hc⟩ := (h.comp_polyPre (enc := encH)
    (f := fun (ell, d, num, den) => (⟨ell, d, num, den⟩ : BiasHdr))
    (.of_eq fun (_, _, _, _) => rfl)
    fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).exists_poly_computableInO
  exact ⟨p, p, hp, hp, hc⟩

/-- Sequential `IndexFold` search ([OpenAI2026ETH], Lemma 6.1) over `0 .. 2 ^ (c * d) - 1`,
returning the first `c × d` check matrix passing `checkLocalCodeDistance`, or the total all-`false`
fallback `listRows c d []` when no candidate passes. -/
@[expose] def findLocalCheckMatrix (c d minDist : ℕ) : List (List Bool) :=
  searchMatrix (fun q : LocalHdr => q.c) (fun q => q.d)
    (fun q => checkLocalCodeDistance q.c q.d q.minDist)
    ⟨c, d, minDist⟩

/-- Soundness of `findLocalCheckMatrix` when a check matrix of distance `minDist` exists. -/
theorem weight_le_of_findLocalCheckMatrix {c d minDist : ℕ}
    (hex : ∃ A : Fin c → Fin d → Bool,
      ∀ w : Fin d → Bool, w ≠ 0 → (∀ i, A i ⬝ᵥ w = false) → minDist ≤ weight w) :
    let H0 := findLocalCheckMatrix c d minDist
    checkLocalCodeDistance c d minDist H0 = true ∧
      H0.length = c ∧ (∀ row ∈ H0, row.length = d) ∧
      ∀ w : Fin d → Bool, w ≠ 0 →
        (∀ i : Fin c, ofList d (H0.getD i.val []) ⬝ᵥ w = false) → minDist ≤ weight w := by
  obtain ⟨A, hA⟩ := hex
  have hcheck : checkLocalCodeDistance c d minDist (findLocalCheckMatrix c d minDist) = true := by
    apply searchMatrix_sound (fun q : LocalHdr => q.c) (fun q => q.d)
      (fun q cand => checkLocalCodeDistance q.c q.d q.minDist cand) ⟨c, d, minDist⟩
    refine ⟨A, (checkLocalCodeDistance_eq_true_iff c d minDist _).2 ⟨List.length_ofFn, by
      simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, List.length_ofFn,
        implies_true], ?_⟩⟩
    intro w hw0 hker
    exact hA w hw0 fun i => by simpa only [ofList_getD_ofFn] using hker i
  exact ⟨hcheck, (checkLocalCodeDistance_eq_true_iff c d minDist _).1 hcheck⟩

/-- Compositional factor-time, polynomial-space certificate for `findLocalCheckMatrix`. -/
theorem findLocalCheckMatrix_cert {α : Type} {encIn : α ↪ List Bool}
    (c d md : α → ℕ) (hc : ComputableInPolyTime c encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hmin : ComputableInPolyTime md encIn encUnary) :
    ∃ cert : NativeCertificate
        (fun a => findLocalCheckMatrix (c a) (d a) (md a)) encIn (encList encBits),
      cert.FactorTimePolySpace (fun a => (2 ^ (c a * d a) + 1) * (2 ^ d a + 1)) := by
  obtain ⟨_, hCheck⟩ := checkLocalCodeDistance_cert_aux
  obtain ⟨_, h⟩ := searchMatrix_cert (wCheck := fun q : LocalHdr => q.d)
    (qOf := fun a => (⟨c a, d a, md a⟩ : LocalHdr))
    (rowsOf := fun q => q.c) (colsOf := fun q => q.d)
    (check := fun q => checkLocalCodeDistance q.c q.d q.minDist)
    (by polytime) (by polytime) (by polytime)
    ⟨_, hCheck.comp_polyPre (enc := encProd encLocalHdr (encList encBits))
      (f := fun x : LocalHdr × List (List Bool) => (⟨x.1, x.2⟩ : LocalQ))
      (.of_eq fun _ => rfl) fun _ => Nat.le_add_left 1 _⟩
  exact ⟨_, h.congr fun _ => rfl⟩

/-- Native `ComputableInOWithOutput` certificate for `findLocalCheckMatrix`. -/
theorem findLocalCheckMatrix_computableInO :
    ∃ pT pS : ℕ → ℕ, Cslib.PolynomiallyBounded pT ∧ Cslib.PolynomiallyBounded pS ∧
      let encH := encLocalCodeParams
      ComputableInOWithOutput (fun (c, d, minDist) => findLocalCheckMatrix c d minDist)
        encH (encList encBits)
        (fun p => let (c, d, _) := p; (2 ^ (c * d) + 1) * (2 ^ d + 1) * pT (encH p).length)
        (fun p => pS (encH p).length) := by
  obtain ⟨_, h⟩ := findLocalCheckMatrix_cert (encIn := encLocalHdr)
    LocalHdr.c LocalHdr.d LocalHdr.minDist
    (encLocalHdr_c_polyTime .id') (encLocalHdr_d_polyTime .id')
    (encLocalHdr_minDist_polyTime .id')
  obtain ⟨p, hp, hc⟩ := (h.comp_polyPre (enc := encLocalCodeParams)
    (f := fun (c, d, minDist) => (⟨c, d, minDist⟩ : LocalHdr))
    (.of_eq fun (_, _, _) => rfl)
    fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).exists_poly_computableInO
  exact ⟨p, p, hp, hp, hc⟩

end Cslib.Complexity.InitialTestsSearch

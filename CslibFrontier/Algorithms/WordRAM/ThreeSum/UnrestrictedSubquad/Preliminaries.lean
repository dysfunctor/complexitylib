/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ExactTriangle.Defs
public import CslibFrontier.Algorithms.ThreeSum.Convolution
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import CslibFrontier.Computability.WordRAM.Time

import Mathlib.Tactic.Linarith

/-!
# Input Domains, Width Admissibility, and Slab Combinatorics for Unrestricted 3SUM

This module supplies the pure mathematical definitions and combinatorial lemmas shared by the
unrestricted-weight Word-RAM algorithms for Zero-Weight Triangle (`[Chan2008]`) and
Convolution-3SUM (`[VassilevskaWilliamsWilliams2013]`):

1. **Unrestricted input domains and encodings:** `ZeroTriangleInstance`, its flat row-major
   unsigned encoding `ZeroTriangleInstance.encode`, and the width-admissibility predicates
   `ZeroTriangleInstance.Admissible` and `conv3SumAdmissible` imposing no polynomial magnitude
   restriction on signed edge or array weights.
2. **Length-only slab schedule and unsigned shift:** `chanSlabSize` (depending only on matrix
   dimension `t`, never on word width `W`) and `shiftSigned` mapping `[-M, M]` into `[0, 2M]`.
3. **Fisher–Yates permutation decoding and slab-order partition:** the bijection `fyDecode`
   between `Fin n!` and permutations of `List.range n`, and the lexicographic slab-order
   predicate `SlabPermMatches` together with its unique witness theorem.

## Main definitions

* `ZeroTriangleInstance`, `ZeroTriangleInstance.encode`, `ZeroTriangleInstance.Admissible`:
  unrestricted-weight tripartite Zero-Weight Triangle instances, encoding, and width admissibility.
* `conv3SumAdmissible`: unrestricted-weight width admissibility for Convolution-3SUM.
* `chanSlabSize`: length-only discrete slab-size schedule.
* `shiftSigned`: non-negative shift `z ↦ z + M` on `[-M, M]`.
* `fyStep`, `fyDecodeLoop`, `fyDecode`: Fisher–Yates factorial-number-system permutation decoder.
* `SlabPermMatches`: strict lexicographic ordering of a slab's values under a permutation `π`.

## Main results

* `ZeroTriangleInstance.inputFits_of_admissible`, `inputAdmissible_zeroTriangle`: every
  Zero-Weight Triangle instance fits at every admissible width and admits some fitting width.
* `inputFits_of_conv3SumAdmissible`, `inputAdmissible_conv3Sum`: analogous fitting and
  admissibility guarantees for arbitrary signed integer lists.
* `chanSlabSize_work_le`: the product `d! · (⌈log₂(2t)⌉ + 2)^d · 2^d` stays bounded by `t + 2`.
* `existsUnique_fyDecode_slabPermMatches`: every weight vector matches a unique Fisher–Yates
  permutation index `< d!`.

## Implementation notes

`shiftSigned` maps signed values with `|z| ≤ M` into `[0, 2M]` so that all comparisons and
difference keys run using standard unsigned Word-RAM arithmetic without width queries. Pure
matrix/encoding helpers (`encodeMatrix`, `shiftSigned`, `fyStep`, `fyDecodeLoop`, `fyDecode`,
`SlabPermMatches`) are `@[expose]` so downstream execution modules can unfold them directly.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
* [V. Vassilevska Williams and R. Williams, *Finding, minimizing, and counting weighted
  subgraphs*][VassilevskaWilliamsWilliams2013]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM

/-! ## Input Domains, Encodings, and Unrestricted Width Admissibility -/

/-- An unrestricted-weight Zero-Weight Triangle instance: `t` vertices per part and three
`t × t` signed integer edge-weight matrices, with no polynomial magnitude restriction. -/
structure ZeroTriangleInstance where
  /-- Number of vertices in each of the three parts `A`, `B`, `C`. -/
  t : ℕ
  /-- Edge weights between parts `A` and `B`. -/
  wAB : Fin t → Fin t → ℤ
  /-- Edge weights between parts `B` and `C`. -/
  wBC : Fin t → Fin t → ℤ
  /-- Edge weights between parts `A` and `C`. -/
  wAC : Fin t → Fin t → ℤ

/-- Row-major flat unsigned encoding of a `t × t` signed integer matrix using `Signed.encode`. -/
@[expose] def encodeMatrix {t : ℕ} (M : Fin t → Fin t → ℤ) : List ℕ :=
  (List.finRange t).flatMap fun a =>
    (List.finRange t).map fun b => Signed.encode (M a b)

/-- Flat unsigned Word-RAM encoding of a `ZeroTriangleInstance`: `t` followed by row-major
`Signed.encode` entries of `wAB`, `wBC`, and `wAC` (length `1 + 3 * t * t`). -/
@[expose] def ZeroTriangleInstance.encode (I : ZeroTriangleInstance) : List ℕ :=
  I.t :: (encodeMatrix I.wAB ++ encodeMatrix I.wBC ++ encodeMatrix I.wAC)

/-- Unrestricted-weight width admissibility for Zero-Weight Triangle: physical word width
`W ≥ 6 * ⌈log₂(t + 2)⌉` and each weight satisfies `z.natAbs < 2 ^ (W - 4)`. -/
@[expose] def ZeroTriangleInstance.Admissible (I : ZeroTriangleInstance) (W : ℕ) : Prop :=
  6 * Nat.clog 2 (I.t + 2) ≤ W ∧
    ∀ a b : Fin I.t,
      (I.wAB a b).natAbs < 2 ^ (W - 4) ∧
      (I.wBC a b).natAbs < 2 ^ (W - 4) ∧
      (I.wAC a b).natAbs < 2 ^ (W - 4)

/-- Unrestricted-weight width admissibility for Convolution-3SUM over an arbitrary integer list:
`W ≥ max 8 (6 * ⌈log₂(n + 2)⌉)` and every entry satisfies `z.natAbs < 2 ^ (W - 6)`. -/
@[expose] def conv3SumAdmissible (input : List ℤ) (W : ℕ) : Prop :=
  max 8 (6 * Nat.clog 2 (input.length + 2)) ≤ W ∧
    ∀ z ∈ input, z.natAbs < 2 ^ (W - 6)

private def maxAbsList : List ℤ → ℕ
  | [] => 0
  | z :: zs => max z.natAbs (maxAbsList zs)

private theorem le_maxAbsList {xs : List ℤ} {z : ℤ} (hz : z ∈ xs) :
    z.natAbs ≤ maxAbsList xs := by
  induction xs with
  | nil => cases hz
  | cons a tl ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

/-- The flat row-major encoding of a `t × t` matrix has length `t * t`. -/
theorem length_encodeMatrix {t : ℕ} (M : Fin t → Fin t → ℤ) :
    (encodeMatrix M).length = t * t := by
  unfold encodeMatrix
  rw [List.length_flatMap]
  have hmap : (List.finRange t).map (fun a : Fin t =>
      ((List.finRange t).map fun b => Signed.encode (M a b)).length) =
      List.replicate t t := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Indexing into a flattened list of constant-length `t` rows at `p * t + q`. -/
private theorem getElem_flatMap_fixedLen {α β : Type*} {t : ℕ} (row : α → List β)
    (hrow_len : ∀ r, (row r).length = t) :
    ∀ (L : List α) (p q : ℕ) (hp : p < L.length) (hq : q < t)
      (hidx : p * t + q < (L.flatMap row).length),
      (L.flatMap row)[p * t + q]'hidx = (row (L[p]'hp))[q]'(hrow_len (L[p]'hp) ▸ hq)
  | [], _, _, hp, _, _ => absurd hp (Nat.not_lt_zero _)
  | x :: xs, 0, q, _, hq, _ => by
    simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
    exact List.getElem_append_left (hrow_len x ▸ hq)
  | x :: xs, p + 1, q, hp, hq, hidx => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    have hge : (row x).length ≤ (p + 1) * t + q := by
      rw [hrow_len]
      nlinarith
    rw [List.getElem_append_right hge]
    have hsub : (p + 1) * t + q - (row x).length = p * t + q := by
      rw [hrow_len]
      ring_nf
      omega
    simp only [hsub]
    exact getElem_flatMap_fixedLen row hrow_len xs p q (Nat.lt_of_succ_lt_succ hp) hq _

/-- Entry `a * t + b` of `encodeMatrix M` is `Signed.encode (M a b)`. -/
theorem getElem_encodeMatrix {t : ℕ} (M : Fin t → Fin t → ℤ)
    (a b : Fin t) (h : a.val * t + b.val < (encodeMatrix M).length) :
    (encodeMatrix M)[a.val * t + b.val]'h = Signed.encode (M a b) := by
  let row : Fin t → List ℕ := fun r => (List.finRange t).map fun c => Signed.encode (M r c)
  have hrow_len (r : Fin t) : (row r).length = t := by
    simp only [row, List.length_map, List.length_finRange]
  have ha : a.val < (List.finRange t).length := by
    simp only [List.length_finRange]
    exact a.isLt
  have hres := getElem_flatMap_fixedLen row hrow_len (List.finRange t) a.val b.val ha b.isLt h
  simp only [row, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hres
  exact hres

/-- Membership characterization for `encodeMatrix M`. -/
theorem mem_encodeMatrix_iff {t : ℕ} {M : Fin t → Fin t → ℤ} {v : ℕ} :
    v ∈ encodeMatrix M ↔ ∃ a b : Fin t, Signed.encode (M a b) = v := by
  simp only [encodeMatrix, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]

/-- Power-of-two upper bound `(t + 2)^k ≤ 2^(k * ⌈log₂(t + 2)⌉)`. -/
theorem two_pow_mul_clog_ge (k t : ℕ) :
    (t + 2) ^ k ≤ 2 ^ (k * Nat.clog 2 (t + 2)) := by
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two (t + 2)) k

private theorem fits_signed_encode_of_lt_two_pow_sub {z : ℤ} {W k : ℕ}
    (hk : 1 ≤ k) (hkW : k ≤ W) (hm : z.natAbs < 2 ^ (W - k)) : Fits W (Signed.encode z) := by
  have he := Signed.encode_le_two_mul_add_one (Nat.le_sub_one_of_lt hm)
  have hpos : 0 < 2 ^ (W - k) := Nat.two_pow_pos _
  have hpow : 2 * 2 ^ (W - k) ≤ 2 ^ W := by
    calc 2 * 2 ^ (W - k) = 2 ^ (W - k + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
  unfold Fits
  omega

/-- Linear combinations `c * m + d` fit in `W` bits when `m < 2^(W - k)` and `c + d ≤ 2^k`. -/
theorem fits_of_mul_add_le_pow {W k m c d : ℕ}
    (hk : k ≤ W) (hc : 0 < c) (hm : m < 2 ^ (W - k)) (hcd : c + d ≤ 2 ^ k) :
    Fits W (c * m + d) := by
  have hpos : 1 ≤ 2 ^ (W - k) := Nat.one_le_two_pow
  have hpow : 2 ^ k * 2 ^ (W - k) = 2 ^ W := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have h1 : c * m + c ≤ c * 2 ^ (W - k) := by
    have : m + 1 ≤ 2 ^ (W - k) := hm
    nlinarith
  have h2 : d ≤ d * 2 ^ (W - k) := Nat.le_mul_of_pos_right d hpos
  have h3 : (c + d) * 2 ^ (W - k) ≤ 2 ^ k * 2 ^ (W - k) := Nat.mul_le_mul_right _ hcd
  unfold Fits
  nlinarith

private theorem natAbs_lt_two_pow_of_le_maxAbs {M W k : ℕ} {z : ℤ}
    (hW : Nat.log 2 (M + 1) + (k + 1) ≤ W) (hz : z.natAbs ≤ M) :
    z.natAbs < 2 ^ (W - k) := by
  have h1 : M + 1 < 2 ^ (Nat.log 2 (M + 1) + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (M + 1)
  have h2 : Nat.log 2 (M + 1) + 1 ≤ W - k := by omega
  exact (hz.trans_lt (Nat.lt_succ_self M)).trans (h1.trans_le (Nat.pow_le_pow_right (by decide) h2))

private theorem inputFits_signedMap {input : List ℤ} {W c k : ℕ}
    (hc : 2 ≤ c) (hk : 1 ≤ k) (hkW : k ≤ W) (hWc : c * Nat.clog 2 (input.length + 2) ≤ W)
    (hbd : ∀ z ∈ input, z.natAbs < 2 ^ (W - k)) : InputFits W (input.map Signed.encode) := by
  have hpow : (input.length + 2) ^ c ≤ 2 ^ W :=
    (two_pow_mul_clog_ge c input.length).trans (Nat.pow_le_pow_right (by decide) hWc)
  refine ⟨?_, fun v hv => ?_⟩
  · unfold Fits
    rw [List.length_map]
    have h1 : input.length < (input.length + 2) ^ 2 := by nlinarith
    have h2 : (input.length + 2) ^ 2 ≤ (input.length + 2) ^ c :=
      Nat.pow_le_pow_right (by omega) hc
    omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    exact fits_signed_encode_of_lt_two_pow_sub hk hkW (hbd z hz)

/-- Every `ZeroTriangleInstance` fits at any admissible width `W`. -/
theorem ZeroTriangleInstance.inputFits_of_admissible {I : ZeroTriangleInstance} {W : ℕ}
    (hW : I.Admissible W) : InputFits W I.encode := by
  obtain ⟨hW6, hbd⟩ := hW
  have hclog : 1 ≤ Nat.clog 2 (I.t + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  have hpow6 : (I.t + 2) ^ 6 ≤ 2 ^ W :=
    (two_pow_mul_clog_ge 6 I.t).trans (Nat.pow_le_pow_right (by decide) hW6)
  have hpow_ge : (I.t + 2) ^ 2 ≤ (I.t + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow_3 : (I.t + 2) ^ 3 ≤ (I.t + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hlen : I.encode.length = 1 + 3 * (I.t * I.t) := by
    simp only [ZeroTriangleInstance.encode, List.length_cons, List.length_append,
      length_encodeMatrix]
    omega
  refine ⟨?_, fun v hv => ?_⟩
  · unfold Fits
    rw [hlen]
    have h1 : 1 + 3 * (I.t * I.t) < (I.t + 2) ^ 3 := by
      have : (I.t + 2) ^ 3 = I.t * I.t * I.t + 6 * (I.t * I.t) + 12 * I.t + 8 := by ring
      omega
    omega
  · simp only [ZeroTriangleInstance.encode, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | ((h1 | h2) | h3)
    · have : I.t < (I.t + 2) ^ 2 := by nlinarith
      unfold Fits
      omega
    · obtain ⟨a, b, rfl⟩ := mem_encodeMatrix_iff.mp h1
      obtain ⟨hAB, _, _⟩ := hbd a b
      exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) hAB
    · obtain ⟨a, b, rfl⟩ := mem_encodeMatrix_iff.mp h2
      obtain ⟨_, hBC, _⟩ := hbd a b
      exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) hBC
    · obtain ⟨a, b, rfl⟩ := mem_encodeMatrix_iff.mp h3
      obtain ⟨_, _, hAC⟩ := hbd a b
      exact fits_signed_encode_of_lt_two_pow_sub (by decide) (by omega) hAC

/-- Every `ZeroTriangleInstance` has an admissible fitting word width (unrestricted universe). -/
theorem inputAdmissible_zeroTriangle :
    InputAdmissible (fun _ (I : ZeroTriangleInstance) => I.encode)
      ZeroTriangleInstance.Admissible := by
  intro I
  let flatM : List ℤ :=
    (List.finRange I.t).flatMap fun a =>
      (List.finRange I.t).flatMap fun b => [I.wAB a b, I.wBC a b, I.wAC a b]
  let M := maxAbsList flatM
  let W := max (6 * Nat.clog 2 (I.t + 2)) (Nat.log 2 (M + 1) + 5)
  have hAd : I.Admissible W := by
    refine ⟨le_max_left _ _, fun a b => ?_⟩
    have hlt (z : ℤ) (hz : z ∈ ([I.wAB a b, I.wBC a b, I.wAC a b] : List ℤ)) :
        z.natAbs < 2 ^ (W - 4) :=
      natAbs_lt_two_pow_of_le_maxAbs (le_max_right _ _) (le_maxAbsList (by
        simp only [flatM, List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨a, b, hz⟩))
    exact ⟨hlt _ (by simp), hlt _ (by simp), hlt _ (by simp)⟩
  exact ⟨W, hAd, I.inputFits_of_admissible hAd⟩

/-- Every list of integers fits at any `conv3SumAdmissible` width `W`. -/
theorem inputFits_of_conv3SumAdmissible {input : List ℤ} {W : ℕ}
    (hW : conv3SumAdmissible input W) : InputFits W (input.map Signed.encode) := by
  have h8 : 8 ≤ W := (le_max_left _ _).trans hW.1
  exact inputFits_signedMap (by decide) (by decide) (by omega)
    ((le_max_right _ _).trans hW.1) hW.2

/-- Every list of integers has a `conv3SumAdmissible` fitting width (unrestricted universe). -/
theorem inputAdmissible_conv3Sum :
    InputAdmissible (fun _ (input : List ℤ) => input.map Signed.encode) conv3SumAdmissible := by
  intro input
  let W := max (max 8 (6 * Nat.clog 2 (input.length + 2))) (Nat.log 2 (maxAbsList input + 1) + 7)
  have hAd : conv3SumAdmissible input W :=
    ⟨le_max_left _ _, fun _ hz =>
      natAbs_lt_two_pow_of_le_maxAbs (le_max_right _ _) (le_maxAbsList hz)⟩
  exact ⟨W, hAd, inputFits_of_conv3SumAdmissible hAd⟩

/-! ## Length-Only Discrete Parameter Schedule and Unsigned Shift -/

/-- `[Chan2008]` slab size `d(t) = max 1 (⌊log₂(t + 2)⌋ / (3 * ⌊log₂(⌊log₂(t + 2)⌋ + 2)⌋))`,
depending strictly on the matrix dimension `t` (never on physical word width `W`). -/
@[expose] def chanSlabSize (t : ℕ) : ℕ :=
  let b := Nat.log 2 (t + 2)
  max 1 (b / (3 * Nat.log 2 (b + 2)))

/-- Unsigned shift `z ↦ z + M` mapping signed integers with `z.natAbs ≤ M` into `[0, 2 * M]`. -/
@[expose] def shiftSigned (M : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then M - z.natAbs else M + z.natAbs

/-- Coercing `shiftSigned M z` back to `ℤ` recovers `z + M` whenever `z.natAbs ≤ M`. -/
theorem shiftSigned_coe {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) :
    (shiftSigned M z : ℤ) = z + (M : ℤ) := by
  unfold shiftSigned
  split_ifs with h
  · have hna : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt h)
    rw [Nat.cast_sub hz, hna]
    omega
  · have hna : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by omega)
    rw [Nat.cast_add, hna]
    omega

/-- `shiftSigned M z` is bounded above by `2 * M` whenever `z.natAbs ≤ M`. -/
theorem shiftSigned_le_two_mul {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) :
    shiftSigned M z ≤ 2 * M := by
  unfold shiftSigned
  split_ifs <;> omega

/-- Three shifted signed weights sum to `3 * M` iff the underlying signed weights sum to `0`. -/
theorem shiftSigned_sum_three_iff {M : ℕ} {a b c : ℤ}
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (hc : c.natAbs ≤ M) :
    shiftSigned M a + shiftSigned M b + shiftSigned M c = 3 * M ↔ a + b + c = 0 := by
  have ha' := shiftSigned_coe ha
  have hb' := shiftSigned_coe hb
  have hc' := shiftSigned_coe hc
  omega

/-- The slab size `chanSlabSize t` is always at least `1`. -/
theorem chanSlabSize_pos (t : ℕ) : 1 ≤ chanSlabSize t :=
  le_max_left 1 _

/-- When `chanSlabSize t ≥ 2`, the dominance-search work product
`d! * (⌈log₂(2t)⌉ + 2)^d * 2^d` is bounded by `t + 2`. -/
theorem chanSlabSize_work_le {t : ℕ} (hd2 : 2 ≤ chanSlabSize t) :
    (chanSlabSize t).factorial * (Nat.clog 2 (2 * t) + 2) ^ chanSlabSize t *
      2 ^ chanSlabSize t ≤ t + 2 := by
  set b := Nat.log 2 (t + 2)
  set ll := Nat.log 2 (b + 2)
  set d := chanSlabSize t
  set L := Nat.clog 2 (2 * t)
  have hd_eq : d = b / (3 * ll) := by
    have : d = max 1 (b / (3 * ll)) := rfl
    omega
  have hll4 : 4 ≤ ll := by
    by_contra hlt
    have hlt_b : b + 2 < 2 ^ (ll + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (b + 2)
    rcases (by omega : ll = 0 ∨ ll = 1 ∨ ll = 2 ∨ ll = 3) with h | h | h | h <;>
      rw [h] at hd_eq hlt_b <;> norm_num at hd_eq hlt_b <;> omega
  have hb_ge : 24 ≤ b := by
    have := Nat.mul_div_le b (3 * ll)
    have : 2 ≤ b / (3 * ll) := by omega
    nlinarith
  have ht_lt : t + 2 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (t + 2)
  have hL_le : L ≤ b + 2 := by
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    calc 2 * t ≤ 2 * (t + 2) := by omega
      _ ≤ 2 * 2 ^ (b + 1) := Nat.mul_le_mul_left 2 (le_of_lt ht_lt)
      _ = 2 ^ (b + 2) := by ring
  have hb2_lt : b + 2 < 2 ^ (ll + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (b + 2)
  have hL2_le : L + 2 ≤ 2 ^ (ll + 2) := by
    calc L + 2 ≤ 2 * (b + 2) := by omega
      _ ≤ 2 * 2 ^ (ll + 1) := Nat.mul_le_mul_left 2 (le_of_lt hb2_lt)
      _ = 2 ^ (ll + 2) := by ring
  have hd_le : d ≤ 2 ^ (ll + 1) := by
    have : d ≤ b := hd_eq ▸ Nat.div_le_self b (3 * ll)
    omega
  have hmul_exp : d * (2 * ll + 4) ≤ b := by
    have h2 : d * (2 * ll + 4) ≤ d * (3 * ll) := Nat.mul_le_mul_left d (by omega)
    have h3 : d * (3 * ll) ≤ b := by
      rw [hd_eq, Nat.mul_comm]
      exact Nat.mul_div_le b (3 * ll)
    omega
  calc d.factorial * (L + 2) ^ d * 2 ^ d
      ≤ d ^ d * (L + 2) ^ d * 2 ^ d := by
        gcongr
        exact Nat.factorial_le_pow d
    _ ≤ (2 ^ (ll + 1)) ^ d * (2 ^ (ll + 2)) ^ d * 2 ^ d := by gcongr
    _ = 2 ^ ((ll + 1) * d) * 2 ^ ((ll + 2) * d) * 2 ^ (1 * d) := by
        rw [← pow_mul, ← pow_mul, Nat.one_mul]
    _ = 2 ^ (d * (2 * ll + 4)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hmul_exp
    _ ≤ t + 2 := Nat.pow_log_le_self 2 (by omega)

/-! ## Fisher–Yates Factorial Decoding Bijection -/

/-- One swap-and-pop Fisher–Yates step: extracts entry `q` and moves the last entry into slot `q`,
shrinking the remaining pool by one. -/
@[expose] def fyStep (pool : List ℕ) (q : ℕ) : ℕ × List ℕ :=
  let v := pool.getD q 0
  let last := pool.getD (pool.length - 1) 0
  let p' := (pool.set q last).take (pool.length - 1)
  (v, p')

/-- Recursive Fisher–Yates permutation decoder over a mutable pool of size `k`. -/
@[expose] def fyDecodeLoop : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, pool, rem =>
    let q := rem % (k + 1)
    let (v, pool') := fyStep pool q
    v :: fyDecodeLoop k pool' (rem / (k + 1))

/-- Decodes a factorial-system index `idx` into a permutation of `List.range n`. -/
@[expose] def fyDecode (n idx : ℕ) : List ℕ :=
  fyDecodeLoop n (List.range n) idx

/-- Each valid `fyStep` preserves the multiset of elements and shrinks the pool length by one. -/
theorem fyStep_perm {pool : List ℕ} {q : ℕ} (hq : q < pool.length) :
    ((fyStep pool q).1 :: (fyStep pool q).2).Perm pool ∧
      (fyStep pool q).2.length = pool.length - 1 := by
  have hpos : 0 < pool.length := by omega
  have hlast_lt : pool.length - 1 < pool.length := by omega
  have hsplit : pool = pool.take (pool.length - 1) ++ [pool[pool.length - 1]'hlast_lt] := by
    have h1 := List.take_append_drop (pool.length - 1) pool
    have h2 : pool.drop (pool.length - 1) = [pool[pool.length - 1]'hlast_lt] := by
      have hlen_drop : (pool.drop (pool.length - 1)).length =
          ([pool[pool.length - 1]'hlast_lt]).length := by
        simp only [List.length_drop, List.length_singleton]
        omega
      refine List.ext_getElem hlen_drop fun i hi _ => ?_
      have hi0 : i = 0 := by
        simp only [List.length_drop] at hi
        omega
      subst hi0
      simp [List.getElem_drop]
    rw [h2] at h1
    exact h1.symm
  dsimp only [fyStep]
  have hv : pool.getD q 0 = pool[q]'hq := by simp [List.getD_eq_getElem?_getD, hq]
  have hl : pool.getD (pool.length - 1) 0 = pool[pool.length - 1]'hlast_lt := by
    simp [List.getD_eq_getElem?_getD, hlast_lt]
  rw [hv, hl]
  refine ⟨?_, by simp [List.length_take, List.length_set]⟩
  -- Split on whether the chosen index is already the last element of `pool`.
  by_cases hqe : q = pool.length - 1
  · subst hqe
    have htake : (pool.set (pool.length - 1) (pool[pool.length - 1]'hlast_lt)).take
        (pool.length - 1) = pool.take (pool.length - 1) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_take, List.getElem_set]
      have hne : pool.length - 1 ≠ i := by
        simp only [List.length_take, List.length_set] at hi
        omega
      simp [hne]
    rw [htake]
    conv_rhs => rw [hsplit]
    exact (List.perm_append_singleton _ _).symm
  · have hq_lt' : q < pool.length - 1 := by omega
    let pref := pool.take (pool.length - 1)
    have hpref_len : pref.length = pool.length - 1 := by simp [pref]
    have hq_pref : q < pref.length := by omega
    have hpref_q : pref[q]'hq_pref = pool[q]'hq := by simp [pref]
    have hset_take : (pool.set q (pool[pool.length - 1]'hlast_lt)).take (pool.length - 1) =
        pref.set q (pool[pool.length - 1]'hlast_lt) := by
      refine List.ext_getElem (by simp [pref]) fun i hi _ => ?_
      simp only [List.getElem_take, List.getElem_set, pref]
    rw [hset_take]
    have hpref_split : pref = pref.take q ++ [pref[q]'hq_pref] ++ pref.drop (q + 1) := by
      have h1 := List.take_append_drop q pref
      have h2 : pref.drop q = pref[q]'hq_pref :: pref.drop (q + 1) :=
        List.drop_eq_getElem_cons hq_pref
      rw [h2] at h1
      conv_lhs => rw [← h1]
      rw [List.append_assoc, List.singleton_append]
    have hset_split : pref.set q (pool[pool.length - 1]'hlast_lt) =
        pref.take q ++ [pool[pool.length - 1]'hlast_lt] ++ pref.drop (q + 1) := by
      rw [List.set_eq_take_cons_drop _ hq_pref]
      simp [List.append_assoc]
    rw [hset_split]
    conv_rhs => rw [hsplit]
    change (pool[q]'hq :: (pref.take q ++ [pool[pool.length - 1]'hlast_lt] ++
      pref.drop (q + 1))).Perm (pref ++ [pool[pool.length - 1]'hlast_lt])
    conv_rhs => rw [hpref_split, hpref_q]
    have h1 : (pool[q]'hq :: (pref.take q ++ [pool[pool.length - 1]'hlast_lt] ++
        pref.drop (q + 1))).Perm
        (pool[q]'hq :: (pref.take q ++ pref.drop (q + 1) ++
          [pool[pool.length - 1]'hlast_lt])) := by
      refine List.Perm.cons _ ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have h2 : (pool[q]'hq :: (pref.take q ++ pref.drop (q + 1) ++
        [pool[pool.length - 1]'hlast_lt])).Perm
        (pref.take q ++ (pool[q]'hq :: pref.drop (q + 1)) ++
          [pool[pool.length - 1]'hlast_lt]) := by
      simp only [List.append_assoc]
      exact List.perm_middle.symm
    have h3 : pref.take q ++ (pool[q]'hq :: pref.drop (q + 1)) ++
        [pool[pool.length - 1]'hlast_lt] =
        pref.take q ++ [pool[q]'hq] ++ pref.drop (q + 1) ++
          [pool[pool.length - 1]'hlast_lt] := by
      simp [List.append_assoc]
    exact h3 ▸ (h1.trans h2)

private theorem fyDecodeLoop_perm : ∀ (k : ℕ) (pool : List ℕ) (rem : ℕ),
    pool.length = k → (fyDecodeLoop k pool rem).Perm pool
  | 0, pool, _, hlen => by
    cases pool with
    | nil => exact List.Perm.refl _
    | cons _ _ => simp at hlen
  | k + 1, pool, rem, hlen => by
    unfold fyDecodeLoop
    have hq : rem % (k + 1) < pool.length := by
      rw [hlen]
      exact Nat.mod_lt rem (by omega)
    obtain ⟨hperm, hlen'⟩ := fyStep_perm hq
    have hrec := fyDecodeLoop_perm k (fyStep pool (rem % (k + 1))).2 (rem / (k + 1)) (by omega)
    exact (List.Perm.cons _ hrec).trans hperm

private theorem fyDecodeLoop_injective : ∀ (k : ℕ) (pool : List ℕ),
    pool.length = k → pool.Nodup →
    ∀ r₁ r₂ : ℕ, r₁ < k.factorial → r₂ < k.factorial →
      fyDecodeLoop k pool r₁ = fyDecodeLoop k pool r₂ → r₁ = r₂
  | 0, _, _, _, r₁, r₂, hr₁, hr₂, _ => by
    simp only [Nat.factorial_zero] at hr₁ hr₂
    omega
  | k + 1, pool, hlen, hnd, r₁, r₂, hr₁, hr₂, heq => by
    unfold fyDecodeLoop at heq
    obtain ⟨hv_eq, htl_eq⟩ := List.cons.inj heq
    have hq₁ : r₁ % (k + 1) < pool.length := by
      rw [hlen]
      exact Nat.mod_lt r₁ (Nat.succ_pos k)
    have hq₂ : r₂ % (k + 1) < pool.length := by
      rw [hlen]
      exact Nat.mod_lt r₂ (Nat.succ_pos k)
    simp only [List.getD_eq_getElem?_getD, hq₁, hq₂, getElem?_pos, Option.getD_some] at hv_eq
    have hmod_eq : r₁ % (k + 1) = r₂ % (k + 1) := (List.Nodup.getElem_inj_iff hnd).mp hv_eq
    rw [hmod_eq] at htl_eq
    obtain ⟨hperm, hlen'⟩ := fyStep_perm hq₂
    have hnd' : (fyStep pool (r₂ % (k + 1))).2.Nodup :=
      (List.nodup_cons.mp (hperm.nodup_iff.mpr hnd)).2
    have hdiv₁ : r₁ / (k + 1) < k.factorial := Nat.div_lt_of_lt_mul (Nat.factorial_succ k ▸ hr₁)
    have hdiv₂ : r₂ / (k + 1) < k.factorial := Nat.div_lt_of_lt_mul (Nat.factorial_succ k ▸ hr₂)
    have hdiv_eq : r₁ / (k + 1) = r₂ / (k + 1) :=
      fyDecodeLoop_injective k _ (by omega) hnd' _ _ hdiv₁ hdiv₂ htl_eq
    have h1 := Nat.div_add_mod r₁ (k + 1)
    have h2 := Nat.div_add_mod r₂ (k + 1)
    rw [hdiv_eq, hmod_eq] at h1
    omega

/-- `fyDecode n idx` is always a permutation of `List.range n`. -/
theorem fyDecode_perm (n idx : ℕ) : (fyDecode n idx).Perm (List.range n) :=
  fyDecodeLoop_perm n (List.range n) idx List.length_range

private theorem fyDecode_injective {n idx₁ idx₂ : ℕ}
    (h₁ : idx₁ < n.factorial) (h₂ : idx₂ < n.factorial)
    (heq : fyDecode n idx₁ = fyDecode n idx₂) : idx₁ = idx₂ :=
  fyDecodeLoop_injective n (List.range n) List.length_range List.nodup_range idx₁ idx₂ h₁ h₂ heq

private theorem fyDecode_surjective {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range n)) :
    ∃ idx < n.factorial, fyDecode n idx = p := by
  have aux : ∀ (k : ℕ) (pool p : List ℕ), pool.length = k → p.Perm pool →
      ∃ idx < k.factorial, fyDecodeLoop k pool idx = p := by
    intro k
    induction k with
    | zero =>
      intro pool p hlen hp
      have hpnil : pool = [] := List.eq_nil_of_length_eq_zero hlen
      subst hpnil
      have hp' : p = [] := (List.Perm.nil_eq hp.symm).symm
      exact ⟨0, by simp, by simp [fyDecodeLoop, hp']⟩
    | succ k ih =>
      intro pool p hlen hp
      cases p with
      | nil =>
        have hlen_p := hp.length_eq
        simp [hlen] at hlen_p
      | cons hd tl =>
        have hmem : hd ∈ pool := hp.subset List.mem_cons_self
        obtain ⟨q, hq, hpool_q⟩ := List.getElem_of_mem hmem
        have hq_k : q < k + 1 := by omega
        obtain ⟨hstep_perm, hstep_len⟩ := fyStep_perm hq
        have hstep1 : (fyStep pool q).1 = hd := by
          simp [fyStep, List.getD_eq_getElem?_getD, hq, hpool_q]
        rw [hstep1] at hstep_perm
        have htl_perm : tl.Perm (fyStep pool q).2 :=
          (List.perm_cons hd).mp (hp.trans hstep_perm.symm)
        obtain ⟨rem, hrem_lt, hrec⟩ := ih (fyStep pool q).2 tl (by omega) htl_perm
        refine ⟨(k + 1) * rem + q, ?_, ?_⟩
        · rw [Nat.factorial_succ]
          nlinarith
        · unfold fyDecodeLoop
          have hmod : ((k + 1) * rem + q) % (k + 1) = q := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq_k]
          have hdiv : ((k + 1) * rem + q) / (k + 1) = rem := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq_k, Nat.add_zero]
          dsimp only
          rw [hmod, hdiv, hstep1, hrec]
  exact aux n (List.range n) p List.length_range hp

/-! ## Exact Lexicographic Partition Across Slab Permutations -/

/-- A permutation `π` of length `d` matches a value vector `v` when adjacent entries along `π`
are strictly increasing in `(v (π[r]), π[r])`. -/
@[expose] def SlabPermMatches (d : ℕ) (v : ℕ → ℤ) (π : List ℕ) : Prop :=
  ∀ r : ℕ, r + 1 < d →
    v (π.getD r 0) < v (π.getD (r + 1) 0) ∨
      (v (π.getD r 0) = v (π.getD (r + 1) 0) ∧ π.getD r 0 < π.getD (r + 1) 0)

/-- Expresses `SlabPermMatches` for `wAB + wBC` as a family of `d - 1` unsigned dominance
inequalities separating `wAB` on the left from `wBC` on the right. -/
theorem slabPermMatches_iff_shifted {d M : ℕ} {wAB wBC : ℕ → ℤ} {π : List ℕ}
    (hπ_len : π.length = d) (hπ_nd : π.Nodup)
    (hAB : ∀ k, (wAB k).natAbs ≤ M) (hBC : ∀ k, (wBC k).natAbs ≤ M) :
    SlabPermMatches d (fun k => wAB k + wBC k) π ↔
      ∀ r : ℕ, r + 1 < d →
        shiftSigned M (wAB (π.getD r 0)) + (2 * M - shiftSigned M (wAB (π.getD (r + 1) 0))) +
          (if π.getD (r + 1) 0 < π.getD r 0 then 1 else 0) ≤
          shiftSigned M (wBC (π.getD (r + 1) 0)) +
            (2 * M - shiftSigned M (wBC (π.getD r 0))) := by
  refine forall₂_congr fun r hr => ?_
  have hr0 : r < π.length := by omega
  have hr1 : r + 1 < π.length := by omega
  have hne : π.getD r 0 ≠ π.getD (r + 1) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr0,
      List.getElem?_eq_getElem hr1, Option.getD_some]
    intro heq
    have := (List.Nodup.getElem_inj_iff hπ_nd).mp heq
    omega
  set u := π.getD r 0
  set w := π.getD (r + 1) 0
  have hABu := shiftSigned_coe (hAB u)
  have hABw := shiftSigned_coe (hAB w)
  have hBCu := shiftSigned_coe (hBC u)
  have hBCw := shiftSigned_coe (hBC w)
  have hle1 := shiftSigned_le_two_mul (hAB w)
  have hle2 := shiftSigned_le_two_mul (hBC u)
  have hsub1 : ((2 * M - shiftSigned M (wAB w) : ℕ) : ℤ) =
      2 * (M : ℤ) - (shiftSigned M (wAB w) : ℤ) := by omega
  have hsub2 : ((2 * M - shiftSigned M (wBC u) : ℕ) : ℤ) =
      2 * (M : ℤ) - (shiftSigned M (wBC u) : ℤ) := by omega
  by_cases hwu : w < u <;> simp only [hwu, ↓reduceIte, add_zero]
  · constructor <;> intro h
    · omega
    · have h1z : ((shiftSigned M (wAB u) + (2 * M - shiftSigned M (wAB w)) + 1 : ℕ) : ℤ) ≤
          ((shiftSigned M (wBC w) + (2 * M - shiftSigned M (wBC u)) : ℕ) : ℤ) := by
        exact_mod_cast h
      simp only [Nat.cast_add, Nat.cast_one, hsub1, hsub2] at h1z
      omega
  · constructor <;> intro h
    · omega
    · have h1z : ((shiftSigned M (wAB u) + (2 * M - shiftSigned M (wAB w)) : ℕ) : ℤ) ≤
          ((shiftSigned M (wBC w) + (2 * M - shiftSigned M (wBC u)) : ℕ) : ℤ) := by
        exact_mod_cast h
      simp only [Nat.cast_add, hsub1, hsub2] at h1z
      omega

/-- Every value vector `v` on `Fin d` matches a unique Fisher–Yates permutation index `< d!`. -/
theorem existsUnique_fyDecode_slabPermMatches (d : ℕ) (v : ℕ → ℤ) :
    ∃! idx : ℕ, idx < d.factorial ∧ SlabPermMatches d v (fyDecode d idx) := by
  let leKey : ℕ → ℕ → Bool := fun i j => decide (v i < v j ∨ (v i = v j ∧ i ≤ j))
  let p := (List.range d).mergeSort leKey
  have hp_perm : p.Perm (List.range d) := List.mergeSort_perm (List.range d) leKey
  have hp_len : p.length = d := hp_perm.length_eq.trans List.length_range
  have hp_nd : p.Nodup := hp_perm.nodup_iff.mpr List.nodup_range
  have hp_pw : p.Pairwise (fun i j => leKey i j = true) :=
    List.pairwise_mergeSort (le := leKey)
      (fun a b c hab hbc => by
        simp only [leKey, decide_eq_true_eq] at hab hbc ⊢
        omega)
      (fun a b => by
        simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]
        omega)
      (List.range d)
  -- Phase 1: the merge-sorted permutation satisfies `SlabPermMatches`.
  have hp_match : SlabPermMatches d v p := by
    intro r hr
    have hr0 : r < p.length := by omega
    have hr1 : r + 1 < p.length := by omega
    have hrel := List.pairwise_iff_getElem.mp hp_pw r (r + 1) hr0 hr1 (by omega)
    have hne : p[r]'hr0 ≠ p[r + 1]'hr1 := fun heq => by
      have := (List.Nodup.getElem_inj_iff hp_nd).mp heq
      omega
    simp only [leKey, decide_eq_true_eq] at hrel
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr0,
      List.getElem?_eq_getElem hr1, Option.getD_some]
    omega
  obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := fyDecode_surjective hp_perm
  refine ⟨idx₀, ⟨hidx₀_lt, hidx₀_eq.symm ▸ hp_match⟩, ?_⟩
  -- Phase 2: uniqueness via strict lexicographic order and injectivity of `fyDecode`.
  rintro idx ⟨hidx_lt, hmatch⟩
  apply fyDecode_injective hidx_lt hidx₀_lt
  rw [hidx₀_eq]
  set q := fyDecode d idx
  have hq_perm : q.Perm (List.range d) := fyDecode_perm d idx
  have hq_len : q.length = d := hq_perm.length_eq.trans List.length_range
  have hstrict : ∀ (L : List ℕ), L.length = d → SlabPermMatches d v L →
      L.Pairwise (fun a b => v a < v b ∨ (v a = v b ∧ a < b)) := by
    intro L hL hm
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep := hm j (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < L.length),
        List.getElem?_eq_getElem hj, Option.getD_some] at hstep
      by_cases hij' : i = j
      · subst hij'
        exact hstep
      · have hprev := ih (by omega) (by omega)
        omega
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ => by omega)
    (hstrict q hq_len hmatch) (hstrict p hp_len hp_match) (hq_perm.trans hp_perm.symm)

/-- A matching permutation sorts `v` in non-decreasing order. -/
theorem slabPermMatches_mono {d : ℕ} {v : ℕ → ℤ} {π : List ℕ}
    (hm : SlabPermMatches d v π) {i j : ℕ} (hij : i ≤ j) (hj : j < d) :
    v (π.getD i 0) ≤ v (π.getD j 0) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact le_rfl
  | succ j ih =>
    by_cases hij' : i = j + 1
    · subst hij'
      exact le_rfl
    · have hprev := ih (by omega) (by omega)
      have hstep := hm j hj
      omega

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

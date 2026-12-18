/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.AllToAll
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
import CslibFrontier.Tactic.FinsetCard

/-!
# Multiplicative linear secret sharing and one-round multiplication step

This module provides a standalone algebraic and exact-`PMF` core for multiplicative monotone span
programs and a one-round, view-only-private multiplication gate (after Cramer–Damgård–Maurer,
EUROCRYPT 2000, and `Q2`/`Q3` after Hirt–Maurer, PODC 1997), as an intermediate step toward
MPC multiplication from LSSS (#5829). No primary-source theorem/page locators or
`CslibFrontierResults/` entries are claimed here, and gate privacy is **view-only**
(`I.restrict r.fst`) with an unrestricted `ProbComp` simulator rather than joint view-and-output
`PerfectSemiHonestPrivate` with a PPT efficiency certificate (#5829, #5293).

A monotone span program `P : MonotoneSpanProgram F Party` shares a secret `a` as
`linearShare P k a i = P.matrix i *ᵥ Fin.cons a k`
(`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear`). A family
`ρ : ProductRecombination P` gives party `i` a square matrix `ρ i` over its own rows, and
`localProduct P ρ i u v = u ⬝ᵥ (ρ i *ᵥ v)` combines the tensor entries `u j * v k` of two
shares. `IsMultiplicative P ρ` asserts that the local products of any two sharings add up to the
product of the secrets, equivalently the matrix identity
`∑ i, (P.matrix i)ᵀ * ρ i * P.matrix i = Matrix.single 0 0 1`
(`isMultiplicative_iff_sum_transpose_mul`).

In the gate `mulProtocol P ρ`, party `s` holds a pair of shares, reshares its local product under
a fresh uniform key and sends party `j` its sub-share; party `j` outputs the sum of the sub-shares
it receives. For a multiplicative `ρ` and inputs sharing `a` and `b`, every supported execution
outputs a sharing of `a * b` under the sum of the fresh keys
(`output_mulProtocol_eq_linearShare_mul`). For every coalition `I` that `P` rejects and every
input tuple, the views `I.restrict r.fst` are distributed as `mulViewSim P ρ I` run on the inputs
of `I` alone, where honest senders share `0` (`map_restrict_evalWith_mulProtocol`).

Multiplicativity constrains the access structure: if `P` is multiplicative, no two rejected
coalitions cover the parties (`IsMultiplicative.isQ2`); if it is strongly multiplicative, no three
do (`IsStronglyMultiplicative.isQ3`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.AccessStructure.IsQ2`,
  `Cslib.Crypto.Protocols.SecretSharing.AccessStructure.IsQ3`: no two (three) unauthorized
  coalitions cover the parties.
* `Cslib.Crypto.Protocols.MPC.CDM.ProductRecombination`,
  `Cslib.Crypto.Protocols.MPC.CDM.localProduct`: recombination matrices and a party's local
  product.
* `Cslib.Crypto.Protocols.MPC.CDM.IsMultiplicative`,
  `Cslib.Crypto.Protocols.MPC.CDM.IsStronglyMultiplicative`: multiplicative and strongly
  multiplicative span programs.
* `Cslib.Crypto.Protocols.MPC.CDM.subShare`, `Cslib.Crypto.Protocols.MPC.CDM.mulProtocol`,
  `Cslib.Crypto.Protocols.MPC.CDM.mulViewOf`, `Cslib.Crypto.Protocols.MPC.CDM.mulViewSim`: the
  one-round multiplication gate, its views and its coalition view simulator.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.AccessStructure.isQ2_iff_compl`,
  `Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold_isQ2_iff`,
  `Cslib.Crypto.Protocols.SecretSharing.AccessStructure.threshold_isQ3_iff`: `Q2` says that the
  complement of an unauthorized coalition is authorized; the `t`-threshold structure is `Q2` iff
  `2 * t ≤ card + 1`, and `Q3` iff `3 * t ≤ card + 2`.
* `Cslib.Crypto.Protocols.MPC.CDM.isMultiplicative_iff_sum_transpose_mul`: the matrix form of
  multiplicativity.
* `Cslib.Crypto.Protocols.MPC.CDM.IsMultiplicative.sum_localProduct_linearShare`: the local
  products of sharings of `a` and `b` sum to `a * b`.
* `Cslib.Crypto.Protocols.MPC.CDM.IsMultiplicative.isQ2`,
  `Cslib.Crypto.Protocols.MPC.CDM.IsStronglyMultiplicative.isQ3`,
  `Cslib.Crypto.Protocols.MPC.CDM.IsStronglyMultiplicative.exists_isMultiplicative`: necessity of
  `Q2` and `Q3`.
* `Cslib.Crypto.Protocols.MPC.CDM.sum_linearShare`: finite sums of shares share the sum of secrets
  under the sum of keys.
* `Cslib.Crypto.Protocols.MPC.CDM.evalWith_mulProtocol`,
  `Cslib.Crypto.Protocols.MPC.CDM.output_mulProtocol`,
  `Cslib.Crypto.Protocols.MPC.CDM.output_mulProtocol_eq_linearShare_mul`,
  `Cslib.Crypto.Protocols.MPC.CDM.linearReconstruct_output_mulProtocol_eq_mul`: execution and
  output correctness of the gate.
* `Cslib.Crypto.Protocols.MPC.CDM.map_restrict_evalWith_mulProtocol`,
  `Cslib.Crypto.Protocols.MPC.CDM.bind_map_restrict_evalWith_mulProtocol_eq`: view-only simulation
  for rejected coalitions and secret independence of coalition views on fresh sharings (step
  toward #5829; simulator efficiency tracked in #5293).

## Scope

* Standalone formalization after Cramer, Damgård, and Maurer (EUROCRYPT 2000) and Hirt and Maurer
  (PODC 1997); no primary-source statement numbers or page locators are verified or cited here, and
  this module does not register a cited result in `CslibFrontierResults/` (#5829).
* The converse `Q2` multiplicative monotone span-program doubling construction (every `Q2`
  structure with a span program of size `m` has a multiplicative one of size at most `2 * m`,
  yielding an exact `Q2` characterization) is formalized in
  `CslibFrontier.Crypto.Protocols.MPC.CDM.Multiplicative`. Open gaps tracked in #5829: the `Q3`
  strongly multiplicative span-program construction; security against active adversaries; and joint
  view-and-output privacy against an ideal multiplication functionality
  (`PerfectSemiHonestPrivate`).
* As in `CslibFrontier.Crypto.Protocols.MPC.BGW`, privacy is stated only for the restricted
  views of a rejected coalition, and the simulator is an unrestricted `ProbComp` with no PPT
  efficiency certificate (#5293).
* Messages in `allToAllSchedule` have one type for all receivers, while sub-shares have the
  receiver-dependent type `LinearShare P j`. A message to `j` is therefore the family
  `Pi.single j subshare : SubShares P`, which is zero away from `j`.

## References

* R. Cramer, I. Damgård, and U. Maurer, "General Secure Multi-Party Computation from any Linear
  Secret-Sharing Scheme", EUROCRYPT 2000 (background only; no locators verified here).
* M. Hirt and U. Maurer, "Complete Characterization of Adversaries Tolerable in Secure Multi-Party
  Computation", PODC 1997 (background only; no locators verified here).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.AccessStructure

/-! ### `Q2` and `Q3` access structures -/

section Q2

variable {Party : Type*}

/-- An access structure is `Q2` when no two unauthorized coalitions cover the parties: some party
lies outside both. -/
@[expose] def IsQ2 (A : AccessStructure Party) : Prop :=
  ∀ s t : Finset Party, ¬ A.authorized s → ¬ A.authorized t → ∃ i, i ∉ s ∧ i ∉ t

/-- An access structure is `Q3` when no three unauthorized coalitions cover the parties. -/
@[expose] def IsQ3 (A : AccessStructure Party) : Prop :=
  ∀ s t u : Finset Party, ¬ A.authorized s → ¬ A.authorized t → ¬ A.authorized u →
    ∃ i, i ∉ s ∧ i ∉ t ∧ i ∉ u

/-- A `Q3` access structure is `Q2`. -/
theorem IsQ3.isQ2 {A : AccessStructure Party} (h : A.IsQ3) : A.IsQ2 := fun s t hs ht =>
  let ⟨i, his, hit, _⟩ := h s t s hs ht hs
  ⟨i, his, hit⟩

/-- An access structure is `Q2` iff the complement of every unauthorized coalition is
authorized. -/
theorem isQ2_iff_compl [Fintype Party] [DecidableEq Party] (A : AccessStructure Party) :
    A.IsQ2 ↔ ∀ s : Finset Party, ¬ A.authorized s → A.authorized sᶜ := by
  refine ⟨fun h s hs => ?_, fun h s t hs ht => ?_⟩
  · by_contra hc
    obtain ⟨i, his, hic⟩ := h s sᶜ hs hc
    exact hic (Finset.mem_compl.mpr his)
  · by_contra hcover
    refine ht (A.mono (fun i hi => ?_) (h s hs))
    by_contra hit
    exact hcover ⟨i, Finset.mem_compl.mp hi, hit⟩

/-- The `t`-threshold access structure is `Q2` iff `2 * t ≤ card + 1`: two coalitions of at most
`t - 1` parties each cannot cover the parties. -/
theorem threshold_isQ2_iff [Fintype Party] (t : ℕ) :
    (threshold Party t).IsQ2 ↔ 2 * t ≤ Fintype.card Party + 1 := by
  classical
  refine ⟨fun h => ?_, fun h s u hs hu => ?_⟩
  · by_contra hlt
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset Party)) (n := min (t - 1) (Fintype.card Party))
      (by rw [Finset.card_univ]; exact min_le_right _ _)
    have hsc : sᶜ.card = Fintype.card Party - s.card := Finset.card_compl s
    obtain ⟨i, his, hic⟩ := h s sᶜ
      (by rw [threshold_authorized_iff]; omega) (by rw [threshold_authorized_iff]; omega)
    exact hic (Finset.mem_compl.mpr his)
  · by_contra hcover
    have hsub : (Finset.univ : Finset Party) ⊆ s ∪ u := fun i _ => by
      by_contra hi
      rw [Finset.mem_union, not_or] at hi
      exact hcover ⟨i, hi⟩
    rw [threshold_authorized_iff] at hs hu
    finset_card

/-- The `t`-threshold access structure is `Q3` iff `3 * t ≤ card + 2`: three coalitions of at
most `t - 1` parties each cannot cover the parties. -/
theorem threshold_isQ3_iff [Fintype Party] (t : ℕ) :
    (threshold Party t).IsQ3 ↔ 3 * t ≤ Fintype.card Party + 2 := by
  classical
  refine ⟨fun h => ?_, fun h s u w hs hu hw => ?_⟩
  · by_contra hlt
    have hm : Fintype.card Party ≤ 3 * (t - 1) := by omega
    obtain ⟨e⟩ := Fintype.truncEquivFin Party
    let s := Finset.univ.filter fun p : Party => (e p).val < t - 1
    let u := Finset.univ.filter fun p : Party => t - 1 ≤ (e p).val ∧ (e p).val < 2 * (t - 1)
    let w := Finset.univ.filter fun p : Party => 2 * (t - 1) ≤ (e p).val
    have hcard_ico : ∀ a b : ℕ, ∀ S : Finset Party,
        (∀ p ∈ S, a ≤ (e p).val ∧ (e p).val < b) → S.card ≤ b - a := by
      intro a b S hS
      refine (Finset.card_le_card_of_injOn (fun p => (e p).val)
        (fun p hp => Finset.mem_Ico.mpr (hS p hp))
        (fun x _ y _ hxy => e.injective (Fin.ext hxy))).trans_eq (Nat.card_Ico a b)
    have hs : s.card ≤ t - 1 := by
      simpa [Nat.sub_zero] using hcard_ico 0 (t - 1) s fun p hp =>
        ⟨Nat.zero_le _, (Finset.mem_filter.mp hp).right⟩
    have hu : u.card ≤ t - 1 := by
      have := hcard_ico (t - 1) (2 * (t - 1)) u fun p hp => (Finset.mem_filter.mp hp).right
      omega
    have hw : w.card ≤ t - 1 := by
      have := hcard_ico (2 * (t - 1)) (3 * (t - 1)) w fun p hp =>
        ⟨(Finset.mem_filter.mp hp).right, (e p).isLt.trans_le hm⟩
      omega
    obtain ⟨i, his, hiu, hiw⟩ := h s u w
      (by rw [threshold_authorized_iff]; omega)
      (by rw [threshold_authorized_iff]; omega)
      (by rw [threshold_authorized_iff]; omega)
    simp only [s, u, w, Finset.mem_filter, Finset.mem_univ, true_and] at his hiu hiw
    omega
  · by_contra hcover
    have hsub : (Finset.univ : Finset Party) ⊆ s ∪ u ∪ w := fun i _ => by
      by_contra hi
      rw [Finset.mem_union, Finset.mem_union, not_or, not_or] at hi
      exact hcover ⟨i, hi.left.left, hi.left.right, hi.right⟩
    rw [threshold_authorized_iff] at hs hu hw
    finset_card

end Q2

end Cslib.Crypto.Protocols.SecretSharing.AccessStructure

namespace Cslib.Crypto.Protocols.MPC.CDM

open Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto.Protocols.SecretSharing
open Matrix

/-! ### Multiplicative span programs -/

section Multiplicative

variable {F Party : Type*} [Field F]

/-- A product recombination family for `P`: one square matrix per party, indexed by the rows of
that party. The entry `ρ i j k` is the coefficient of the product of the `j`-th entry of one share
of party `i` with the `k`-th entry of another. -/
abbrev ProductRecombination (P : MonotoneSpanProgram F Party) : Type _ :=
  (i : Party) → Matrix (Fin (P.rowDim i)) (Fin (P.rowDim i)) F

/-- Party `i`'s local product of two of its shares `u` and `v` under `ρ`: the bilinear form
`u ⬝ᵥ (ρ i *ᵥ v) = ∑ j k, ρ i j k * u j * v k`. -/
@[expose] def localProduct (P : MonotoneSpanProgram F Party) (ρ : ProductRecombination P)
    (i : Party) (u v : LinearShare P i) : F :=
  u ⬝ᵥ (ρ i *ᵥ v)

@[simp]
theorem localProduct_zero_left (P : MonotoneSpanProgram F Party) (ρ : ProductRecombination P)
    (i : Party) (v : LinearShare P i) : localProduct P ρ i 0 v = 0 :=
  zero_dotProduct _

@[simp]
theorem localProduct_zero_right (P : MonotoneSpanProgram F Party) (ρ : ProductRecombination P)
    (i : Party) (u : LinearShare P i) : localProduct P ρ i u 0 = 0 := by
  rw [localProduct, Matrix.mulVec_zero, dotProduct_zero]

/-- A party whose recombination matrix is zero contributes no local product. -/
theorem localProduct_eq_zero_of_eq_zero (P : MonotoneSpanProgram F Party)
    {ρ : ProductRecombination P} {i : Party} (hρ : ρ i = 0) (u v : LinearShare P i) :
    localProduct P ρ i u v = 0 := by
  rw [localProduct, hρ, Matrix.zero_mulVec, dotProduct_zero]

/-- Translating the key by `c • Fin.tail x`, for a vector `x` with `x 0 = 1` in the kernel of
party `i`'s rows, turns party `i`'s share of `a` into its share of `a + c`. -/
private theorem linearShare_add_smul_tail (P : MonotoneSpanProgram F Party) (κ : LinearKey P)
    (a c : F) {x : Fin (P.tailDim + 1) → F} (hx0 : x 0 = 1) {i : Party}
    (hx : P.matrix i *ᵥ x = 0) :
    linearShare P (κ + c • Fin.tail x) (a + c) i = linearShare P κ a i := by
  have hcons : (Fin.cons (a + c) (κ + c • Fin.tail x) : Fin (P.tailDim + 1) → F) =
      Fin.cons a κ + c • x := by
    ext j
    induction j using Fin.cases with
    | zero => simp [hx0]
    | succ k => simp [Fin.tail]
  rw [linearShare, hcons, Matrix.mulVec_add, Matrix.mulVec_smul, hx, smul_zero, add_zero,
    linearShare]

/-- Sharing commutes with finite sums: the sum of the shares of `c s` under keys `κ s` is the
share of `∑ s, c s` under the key `∑ s, κ s`. -/
theorem sum_linearShare {ι : Type*} (P : MonotoneSpanProgram F Party) (t : Finset ι)
    (κ : ι → LinearKey P) (c : ι → F) (j : Party) :
    ∑ s ∈ t, linearShare P (κ s) (c s) j = linearShare P (∑ s ∈ t, κ s) (∑ s ∈ t, c s) j := by
  have hcons : (Fin.cons (∑ s ∈ t, c s) (∑ s ∈ t, κ s) : Fin (P.tailDim + 1) → F) =
      ∑ s ∈ t, (Fin.cons (c s) (κ s) : Fin (P.tailDim + 1) → F) := by
    ext k
    induction k using Fin.cases with
    | zero => simp
    | succ k => simp
  simp only [linearShare]
  rw [hcons, Matrix.mulVec_sum]

variable [Fintype Party]

/-- `P` is multiplicative with recombination `ρ` when, for any two vectors `x` and `y` (a secret
followed by a key), the local products of the two sharings sum to the product `x 0 * y 0` of the
secrets. -/
@[expose] def IsMultiplicative (P : MonotoneSpanProgram F Party) (ρ : ProductRecombination P) :
    Prop :=
  ∀ x y : Fin (P.tailDim + 1) → F,
    ∑ i, localProduct P ρ i (P.matrix i *ᵥ x) (P.matrix i *ᵥ y) = x 0 * y 0

/-- `P` is strongly multiplicative when, for every rejected coalition `s`, the parties outside `s`
can recombine products on their own: some multiplicative `ρ` vanishes on `s`. -/
@[expose] def IsStronglyMultiplicative (P : MonotoneSpanProgram F Party) : Prop :=
  ∀ s : Finset Party, ¬ P.Accepts s →
    ∃ ρ : ProductRecombination P, (∀ i ∈ s, ρ i = 0) ∧ IsMultiplicative P ρ

/-- The sum of the local products is the bilinear form of the matrix
`∑ i, (P.matrix i)ᵀ * ρ i * P.matrix i`. -/
private theorem sum_localProduct_mulVec (P : MonotoneSpanProgram F Party)
    (ρ : ProductRecombination P) (x y : Fin (P.tailDim + 1) → F) :
    ∑ i, localProduct P ρ i (P.matrix i *ᵥ x) (P.matrix i *ᵥ y) =
      x ⬝ᵥ ((∑ i, (P.matrix i)ᵀ * ρ i * P.matrix i) *ᵥ y) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localProduct, ← Matrix.vecMul_transpose (P.matrix i) x, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Multiplicativity is a matrix identity: `∑ i, (P.matrix i)ᵀ * ρ i * P.matrix i` is the matrix
with a single `1` in the corner of the secret coordinate. -/
theorem isMultiplicative_iff_sum_transpose_mul (P : MonotoneSpanProgram F Party)
    (ρ : ProductRecombination P) :
    IsMultiplicative P ρ ↔
      ∑ i, (P.matrix i)ᵀ * ρ i * P.matrix i = Matrix.single 0 0 1 := by
  refine ⟨fun h => ?_, fun h x y => ?_⟩
  · ext a b
    have hab := h (Pi.single a 1) (Pi.single b 1)
    rw [sum_localProduct_mulVec, Matrix.mulVec_single_one, single_one_dotProduct] at hab
    refine hab.trans ?_
    rw [Matrix.single_apply]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, eq_comm]
  · rw [sum_localProduct_mulVec, h, Matrix.single_mulVec, one_mul]
    exact dotProduct_single x (y 0) 0

/-- For a multiplicative `ρ`, the local products of sharings of `a` and `b` sum to `a * b`, for
any keys. -/
theorem IsMultiplicative.sum_localProduct_linearShare {P : MonotoneSpanProgram F Party}
    {ρ : ProductRecombination P} (hρ : IsMultiplicative P ρ) (k₁ k₂ : LinearKey P) (a b : F) :
    ∑ i, localProduct P ρ i (linearShare P k₁ a i) (linearShare P k₂ b i) = a * b := by
  simpa [linearShare] using hρ (Fin.cons a k₁) (Fin.cons b k₂)

/-- A multiplicative span program recognizes a `Q2` access structure: two rejected coalitions
cannot cover the parties. Otherwise the kernel vectors of the two coalitions give sharings of `1`
whose local products all vanish. -/
theorem IsMultiplicative.isQ2 {P : MonotoneSpanProgram F Party} {ρ : ProductRecombination P}
    (hρ : IsMultiplicative P ρ) : P.accessStructure.IsQ2 := by
  intro s t hs ht
  by_contra hcover
  obtain ⟨x, hx0, hx⟩ := P.exists_nullVector_of_not_accepts hs
  obtain ⟨y, hy0, hy⟩ := P.exists_nullVector_of_not_accepts ht
  have h := hρ x y
  rw [hx0, hy0, mul_one] at h
  refine one_ne_zero (h.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
  by_cases his : i ∈ s
  · rw [hx i his, localProduct_zero_left]
  · have hit : i ∈ t := by
      by_contra hit
      exact hcover ⟨i, his, hit⟩
    rw [hy i hit, localProduct_zero_right]

/-- A strongly multiplicative span program is multiplicative. -/
theorem IsStronglyMultiplicative.exists_isMultiplicative {P : MonotoneSpanProgram F Party}
    (h : IsStronglyMultiplicative P) : ∃ ρ : ProductRecombination P, IsMultiplicative P ρ :=
  let ⟨ρ, _, hρ⟩ := h ∅ P.not_accepts_empty
  ⟨ρ, hρ⟩

/-- A strongly multiplicative span program recognizes a `Q3` access structure: three rejected
coalitions cannot cover the parties. -/
theorem IsStronglyMultiplicative.isQ3 {P : MonotoneSpanProgram F Party}
    (h : IsStronglyMultiplicative P) : P.accessStructure.IsQ3 := by
  intro s t u hs ht hu
  by_contra hcover
  obtain ⟨ρ, hρu, hρ⟩ := h u hu
  obtain ⟨x, hx0, hx⟩ := P.exists_nullVector_of_not_accepts hs
  obtain ⟨y, hy0, hy⟩ := P.exists_nullVector_of_not_accepts ht
  have hxy := hρ x y
  rw [hx0, hy0, mul_one] at hxy
  refine one_ne_zero (hxy.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
  by_cases his : i ∈ s
  · rw [hx i his, localProduct_zero_left]
  by_cases hit : i ∈ t
  · rw [hy i hit, localProduct_zero_right]
  · have hiu : i ∈ u := by
      by_contra hiu
      exact hcover ⟨i, his, hit, hiu⟩
    exact localProduct_eq_zero_of_eq_zero P (hρu i hiu) _ _

end Multiplicative

/-! ### The one-round multiplication gate -/

section Protocol

variable {F : Type} [Field F] {m : ℕ}

/-- The message type of the gate: a family of sub-shares, one per party. A message to `j` is
`Pi.single j subshare`, which carries the sub-share of `j` and is zero elsewhere. -/
abbrev SubShares (P : MonotoneSpanProgram F (Fin m)) : Type :=
  (j : Fin m) → LinearShare P j

/-- The input of party `i` to the gate: its shares of the two factors. -/
abbrev MulInput (P : MonotoneSpanProgram F (Fin m)) (i : Fin m) : Type :=
  LinearShare P i × LinearShare P i

/-- The sub-share that sender `s`, with input `uv` and fresh key `κ`, addresses to party `j`:
party `j`'s share of the local product of `s`. -/
@[expose] def subShare (P : MonotoneSpanProgram F (Fin m)) (ρ : ProductRecombination P)
    (s : Fin m) (uv : MulInput P s) (κ : LinearKey P) (j : Fin m) : LinearShare P j :=
  linearShare P κ (localProduct P ρ s uv.fst uv.snd) j

/-- Party `i`'s view in `mulProtocol` built from its input `uv_i`, its key `κ_i` and the
sub-shares `inbox_i s` it receives from each sender `s`. -/
@[expose] def mulViewOf (P : MonotoneSpanProgram F (Fin m)) (i : Fin m) (uv_i : MulInput P i)
    (κ_i : LinearKey P) (inbox_i : Fin m → LinearShare P i) :
    PartyView (MulInput P) (fun _ => LinearKey P)
      (allToAllSchedule m (spec := noOracleSpec) (SubShares P)) i where
  input := uv_i
  coins := κ_i
  received :=
    receivedScheduleOfInbox (spec := noOracleSpec) i (fun s => Pi.single i (inbox_i s))
      (allPairs m)

variable [Fintype F]

/-- The one-round multiplication gate over `noOracleSpec`.
1. Each party `s` holds shares `uv_s` of the two factors and samples a fresh uniform key `κ_s`.
2. Party `s` sends each party `j` its sub-share `subShare P ρ s uv_s κ_s j` of the local product
   of `s`, as the message `Pi.single j _`.
3. Each party `j` outputs the sum of the sub-shares addressed to it. -/
@[expose] noncomputable def mulProtocol (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) :
    Protocol m noOracleSpec (allToAllSchedule m (spec := noOracleSpec) (SubShares P))
      (MulInput P) (fun _ => LinearKey P) (fun i => LinearShare P i) where
  sampleCoins _ := ProbComp.uniform (LinearKey P)
  steps :=
    allToAllStepsWith m (spec := noOracleSpec) (Msg := SubShares P)
      (State := fun i => MulInput P i × LinearKey P)
      (Out := fun i => LinearShare P i)
      (fun s st rcv => Pi.single rcv (subShare P ρ s st.fst st.snd rcv))
      (fun i _ inbox => ∑ s, inbox s i)

/-- From its view, party `i` outputs the sum of the sub-shares it received. -/
@[simp]
theorem outputOfView_mulViewOf (P : MonotoneSpanProgram F (Fin m)) (ρ : ProductRecombination P)
    (i : Fin m) (uv_i : MulInput P i) (κ_i : LinearKey P) (inbox_i : Fin m → LinearShare P i) :
    (mulProtocol P ρ).outputOfView i (mulViewOf P i uv_i κ_i inbox_i) = ∑ s, inbox_i s := by
  simp [Protocol.outputOfView, mulProtocol, mulViewOf, outputAt_allToAllStepsWith]

/-- An execution of `mulProtocol` samples uniform keys `κ`; party `i` sees its input, its key and
the sub-shares addressed to it, and outputs their sum. -/
theorem evalWith_mulProtocol (P : MonotoneSpanProgram F (Fin m)) (ρ : ProductRecombination P)
    (uv : (i : Fin m) → MulInput P i) :
    (mulProtocol P ρ).evalWith noOracleWorld uv =
      (PMF.uniformOfFintype (Fin m → LinearKey P)).map fun κ =>
        (fun i => mulViewOf P i (uv i) (κ i) (fun s => subShare P ρ s (uv s) (κ s) i),
         fun i => ∑ s, subShare P ρ s (uv s) (κ s) i) := by
  rw [Protocol.evalWith_eq]
  dsimp only [mulProtocol]
  rw [ProbComp.eval_pi_uniform]
  simp only [evalWith_allToAllStepsWith, PMF.pure_map]
  rw [PMF.map]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin m → LinearKey P)))
    (funext fun κ => congrArg PMF.pure ?_)
  exact Prod.ext (funext fun i => rfl) (funext fun i => outputOfView_mulViewOf P ρ i _ _ _)

/-- On every supported execution and for every input tuple, the outputs of `mulProtocol` are the
sharing, under the sum of the fresh keys, of the sum of the parties' local products. -/
theorem output_mulProtocol (P : MonotoneSpanProgram F (Fin m)) (ρ : ProductRecombination P)
    (uv : (i : Fin m) → MulInput P i)
    {res : ((i : Fin m) → PartyView (MulInput P) (fun _ => LinearKey P)
        (allToAllSchedule m (spec := noOracleSpec) (SubShares P)) i) ×
      ((i : Fin m) → LinearShare P i)}
    (hres : res ∈ ((mulProtocol P ρ).evalWith noOracleWorld uv).support) :
    res.snd = fun i =>
      linearShare P (∑ s, (res.fst s).coins) (∑ s, localProduct P ρ s (uv s).fst (uv s).snd) i := by
  rw [evalWith_mulProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨κ, _, rfl⟩ := hres
  funext i
  exact sum_linearShare P Finset.univ κ _ i

/-- Output correctness of `mulProtocol`: for a multiplicative `ρ` and inputs that are sharings of
`a` and `b` under any keys, every supported execution outputs the sharing of `a * b` under the
sum of the fresh keys. -/
theorem output_mulProtocol_eq_linearShare_mul (P : MonotoneSpanProgram F (Fin m))
    {ρ : ProductRecombination P} (hρ : IsMultiplicative P ρ) (k₁ k₂ : LinearKey P) (a b : F)
    {res : ((i : Fin m) → PartyView (MulInput P) (fun _ => LinearKey P)
        (allToAllSchedule m (spec := noOracleSpec) (SubShares P)) i) ×
      ((i : Fin m) → LinearShare P i)}
    (hres : res ∈ ((mulProtocol P ρ).evalWith noOracleWorld
        (fun i => (linearShare P k₁ a i, linearShare P k₂ b i))).support) :
    res.snd = fun i => linearShare P (∑ s, (res.fst s).coins) (a * b) i := by
  rw [output_mulProtocol P ρ _ hres, hρ.sum_localProduct_linearShare]

/-- On every supported execution of `mulProtocol` with a multiplicative `ρ` on sharings of `a` and
`b`, every accepted coalition reconstructs `a * b` from the outputs. -/
theorem linearReconstruct_output_mulProtocol_eq_mul (P : MonotoneSpanProgram F (Fin m))
    {ρ : ProductRecombination P} (hρ : IsMultiplicative P ρ) (k₁ k₂ : LinearKey P) (a b : F)
    {res : ((i : Fin m) → PartyView (MulInput P) (fun _ => LinearKey P)
        (allToAllSchedule m (spec := noOracleSpec) (SubShares P)) i) ×
      ((i : Fin m) → LinearShare P i)}
    (hres : res ∈ ((mulProtocol P ρ).evalWith noOracleWorld
        (fun i => (linearShare P k₁ a i, linearShare P k₂ b i))).support)
    {s : Finset (Fin m)} (hs : P.Accepts s) :
    linearReconstruct P s (fun i => res.snd i.val) = a * b := by
  rw [output_mulProtocol_eq_linearShare_mul P hρ k₁ k₂ a b hres]
  exact linearReconstruct_linearShare P _ (a * b) hs

/-- The coalition view simulator for `mulProtocol P ρ`. Given only the inputs `uvI` of the
coalition `I`, it samples a uniform key for every party, lets the parties of `I` send their real
sub-shares, and lets every other sender share `0` instead of its local product. -/
@[expose] noncomputable def mulViewSim (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) (I : Finset (Fin m)) (uvI : (i : I) → MulInput P i) :
    ProbComp ((i : I) → PartyView (MulInput P) (fun _ => LinearKey P)
      (allToAllSchedule m (spec := noOracleSpec) (SubShares P)) i) := do
  let κ ← ProbComp.uniform (Fin m → LinearKey P)
  return fun i =>
    mulViewOf P i.val (uvI i) (κ i.val) fun s =>
      if hs : s ∈ I then subShare P ρ s (uvI ⟨s, hs⟩) (κ s) i.val else linearShare P (κ s) 0 i.val

/-- View-only privacy step for `mulProtocol` (intermediate building block toward #5829, with
simulator efficiency tracked in #5293; not joint view-and-output `PerfectSemiHonestPrivate`): for
every coalition `I` that `P` rejects and every input tuple `uv`, the views `I.restrict r.fst` of
`I` are distributed as `mulViewSim P ρ I` run on the inputs of `I` alone. No multiplicativity is
assumed, and `uv` need not consist of sharings. -/
theorem map_restrict_evalWith_mulProtocol (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) {I : Finset (Fin m)} (hI : ¬ P.Accepts I)
    (uv : (i : Fin m) → MulInput P i) :
    ((mulProtocol P ρ).evalWith noOracleWorld uv).map (fun r => I.restrict r.fst) =
      ProbComp.eval (mulViewSim P ρ I (I.restrict uv)) := by
  classical
  obtain ⟨x, hx0, hx⟩ := P.exists_nullVector_of_not_accepts hI
  rw [evalWith_mulProtocol, PMF.map_comp]
  simp only [mulViewSim, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform]
  let δ : Fin m → LinearKey P := fun s =>
    if s ∈ I then 0 else localProduct P ρ s (uv s).fst (uv s).snd • Fin.tail x
  conv_lhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_add_right δ, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun κ => funext fun ⟨i, hi⟩ => ?_)
  have hκi : (κ + δ) i = κ i := by simp [δ, hi]
  simp only [Function.comp_def, Finset.restrict, hκi]
  refine congrArg (mulViewOf P i (uv i) (κ i)) (funext fun s => ?_)
  by_cases hs : s ∈ I
  · simp [δ, hs]
  · have hshare := linearShare_add_smul_tail P (κ s) 0
      (localProduct P ρ s (uv s).fst (uv s).snd) hx0 (hx i hi)
    rw [zero_add] at hshare
    simp only [hs, ↓reduceDIte, subShare, Pi.add_apply, δ, ↓reduceIte]
    exact hshare

/-- View-only privacy step on fresh sharings (intermediate building block toward #5829, with
simulator efficiency tracked in #5293; not joint view-and-output `PerfectSemiHonestPrivate`): when
the two factors `a` and `b` are shared under independent uniform keys and the parties run
`mulProtocol`, the views `I.restrict r.fst` of a rejected coalition `I`, which include its input
shares, have a distribution that does not depend on `(a, b)`. -/
theorem bind_map_restrict_evalWith_mulProtocol_eq (P : MonotoneSpanProgram F (Fin m))
    (ρ : ProductRecombination P) {I : Finset (Fin m)} (hI : ¬ P.Accepts I) (a b a' b' : F) :
    ((PMF.uniformOfFintype (LinearKey P × LinearKey P)).bind fun k =>
        ((mulProtocol P ρ).evalWith noOracleWorld
          (fun i => (linearShare P k.fst a i, linearShare P k.snd b i))).map
          (fun r => I.restrict r.fst)) =
      (PMF.uniformOfFintype (LinearKey P × LinearKey P)).bind fun k =>
        ((mulProtocol P ρ).evalWith noOracleWorld
          (fun i => (linearShare P k.fst a' i, linearShare P k.snd b' i))).map
          (fun r => I.restrict r.fst) := by
  obtain ⟨x, hx0, hx⟩ := P.exists_nullVector_of_not_accepts hI
  simp only [map_restrict_evalWith_mulProtocol P ρ hI]
  let δ : LinearKey P × LinearKey P := ((a' - a) • Fin.tail x, (b' - b) • Fin.tail x)
  conv_rhs => rw [← Cslib.Probability.PMF.uniformOfFintype_map_add_right δ, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  refine congrArg (fun uvI => ProbComp.eval (mulViewSim P ρ I uvI))
    (funext fun ⟨i, hi⟩ => ?_)
  have h₁ := linearShare_add_smul_tail P k.fst a (a' - a) hx0 (hx i hi)
  have h₂ := linearShare_add_smul_tail P k.snd b (b' - b) hx0 (hx i hi)
  rw [add_sub_cancel] at h₁ h₂
  simp only [Finset.restrict, Prod.fst_add, Prod.snd_add, δ, h₁, h₂]

end Protocol

end Cslib.Crypto.Protocols.MPC.CDM

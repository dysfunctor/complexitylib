/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.CSSCode
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small-Set Boundary Expansion and Soundness-Free Low-Syndrome Clustering for CSS Codes

Good quantum LDPC codes (such as quantum Tanner codes [LeverrierZemor2022]) do not in general
satisfy full-space linear local-testability soundness (`CSSCode.HasSoundnessZ`,
`CSSCode.HasSoundnessX`), which remains an open problem (`qLTC`). To prove constant-energy-density
circuit depth lower bounds without global soundness, [AnshuBreuckmannNirkhe2023, §2–§3] replaces
global local testability with **small-set boundary expansion** (linear syndrome growth on
low-weight stabilizer-coset representatives) and clusters low-syndrome strings directly into
pairwise well-separated coset-ball neighborhoods without requiring proximity to codewords.

This module formalizes three layers on top of `CslibFrontier.Foundations.Quantum.CSSCode`:

1. **Small-set boundary expansion predicates and basic consequences
   (`CSSCode.HasSmallSetBoundaryExpansionZ`, `CSSCode.HasSmallSetBoundaryExpansionX`,
   `CSSCode.hasSmallSetBoundaryExpansionZ_iff_minimalRep`,
   `CSSCode.hasDistanceZ_of_smallSetBoundaryExpansionZ` and `X`-duals):**
   A CSS code has `Z`-sector small-set boundary expansion `(β, γ)` if every `e : Fin n → Bool`
   with quotient distance `codeDist C.stabX e ≤ β` satisfies
   `γ · codeDist C.stabX e ≤ |hz *ᵥ e|`. This is equivalent to the same bound restricted to
   minimum-weight coset representatives (`hammingNorm e = codeDist C.stabX e`), and with `0 < γ`
   it automatically implies `CSSCode.HasDistanceZ (β + 1)`.
2. **Strict weakening relative to global soundness
   (`CSSCode.hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ`, `soundnessSeparationCSSCode`,
   `soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ`,
   `soundnessSeparationCSSCode_soundnessZ_le` and `X`-duals):**
   Global soundness `HasSoundnessZ sZ` together with distance `dZ ≥ 2 β` implies
   `HasSmallSetBoundaryExpansionZ β (sZ · mZ / n)`. Conversely, the explicit `2 k`-qubit family
   `soundnessSeparationCSSCode k` (with `logicalDim = 0`) satisfies both `Z`- and `X`-sector
   small-set boundary expansion at linear radius `β = k / 2 = n / 4` and unit expansion `γ = 1`,
   while every global soundness parameter satisfies `sZ ≤ 2 / k` and `sX ≤ 2 / k`.
3. **ABN22 soundness-free low-syndrome clustering (`CSSCode.lowSyndromeSetZ`,
   `CSSCode.one_sub_le_sum_diagProbZ_lowSyndromeSetZ`, `CSSCode.exists_smallSet_clustersZ` and
   `X`-duals):**
   Using only `CSSCode.energy_eq_expected_syndrome` (no global soundness), Markov's inequality
   concentrates `diagProbZ ρ` onto `lowSyndromeSetZ (γ · r / 2)`. Whenever `2 r ≤ β` and
   `HasSmallSetBoundaryExpansionZ β γ` (`0 < γ`), the quotient distance `codeDist C.stabX (z₁ + z₂)`
   between any two low-syndrome strings exhibits a forbidden gap `(r, β]`. Consequently,
   `codeDist C.stabX (z₁ + z₂) ≤ r` is an equivalence relation on `lowSyndromeSetZ (γ · r / 2)`
   partitioning it into pairwise `> β`-Hamming-separated clusters, each contained in some
   `C.clusterZ r z₀` (centered at a possibly non-codeword `z₀`) and therefore of cardinality at
   most `Nat.card C.stabX · |B_H(n, r)|`.

## Main definitions

* `Cslib.Quantum.CSSCode.HasSmallSetBoundaryExpansionZ`,
  `Cslib.Quantum.CSSCode.HasSmallSetBoundaryExpansionX`:
  small-set boundary/syndrome expansion on low-weight stabilizer cosets.
* `Cslib.Quantum.CSSCode.lowSyndromeSetZ`, `Cslib.Quantum.CSSCode.lowSyndromeSetX`:
  sets of bit strings whose `Z`- or `X`-syndrome weight is at most a threshold `τ`.
* `Cslib.Quantum.soundnessSeparationMatrix`, `Cslib.Quantum.soundnessSeparationCSSCode`:
  explicit `2 k`-qubit CSS code family separating linear-radius small-set boundary expansion from
  constant-parameter global soundness.

## Main results

* `Cslib.Quantum.CSSCode.hasSmallSetBoundaryExpansionZ_iff_minimalRep`,
  `Cslib.Quantum.CSSCode.hasSmallSetBoundaryExpansionX_iff_minimalRep`:
  equivalence between quotient-distance and minimum-weight-representative formulations.
* `Cslib.Quantum.CSSCode.hasDistanceZ_of_smallSetBoundaryExpansionZ`,
  `Cslib.Quantum.CSSCode.hasDistanceX_of_smallSetBoundaryExpansionX`:
  small-set boundary expansion up to `β` implies quantum distance at least `β + 1`.
* `Cslib.Quantum.CSSCode.hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ`,
  `Cslib.Quantum.CSSCode.hasSmallSetBoundaryExpansionX_of_hasSoundnessX`:
  global soundness plus distance `≥ 2 β` implies small-set boundary expansion.
* `Cslib.Quantum.soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ`,
  `Cslib.Quantum.soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionX`,
  `Cslib.Quantum.soundnessSeparationCSSCode_soundnessZ_le`,
  `Cslib.Quantum.soundnessSeparationCSSCode_soundnessX_le`:
  asymptotic separation of small-set boundary expansion from global soundness.
* `Cslib.Quantum.CSSCode.one_sub_le_sum_diagProbZ_lowSyndromeSetZ`,
  `Cslib.Quantum.CSSCode.one_sub_le_sum_diagProbX_lowSyndromeSetX`:
  soundness-free Markov concentration onto low-syndrome strings.
* `Cslib.Quantum.CSSCode.exists_smallSet_clustersZ`,
  `Cslib.Quantum.CSSCode.exists_smallSet_clustersX`:
  ABN22 soundness-free clustering of low-syndrome strings into pairwise `> β`-separated,
  volume-bounded clusters ([AnshuBreuckmannNirkhe2023, §2–§3]).

## References

* [A. Anshu, N. P. Breuckmann, C. Nirkhe, *NLTS Hamiltonians from Good Quantum Codes*]
  [AnshuBreuckmannNirkhe2023], §2–§3
* [A. Leverrier, G. Zémor, *Quantum Tanner Codes*][LeverrierZemor2022]
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString

/-! ### 1. Quotient Hamming metric properties of `codeDist` -/

/-- Shifting a vector by an element of `S` preserves `codeDist S`. -/
theorem codeDist_add_mem {n : ℕ} (S : Submodule Bool (Fin n → Bool))
    {x u : Fin n → Bool} (hu : u ∈ S) :
    codeDist S (x + u) = codeDist S x := by
  apply le_antisymm
  · obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_codeDist S x
    have hcu : c + u ∈ S := S.add_mem hc hu
    calc codeDist S (x + u)
        ≤ hammingDist (x + u) (c + u) := codeDist_le S hcu
      _ = hammingDist x c := hammingDist_add_right x c u
      _ = codeDist S x := hdist
  · obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_codeDist S (x + u)
    have hcu : c + u ∈ S := S.add_mem hc hu
    calc codeDist S x
        ≤ hammingDist x (c + u) := codeDist_le S hcu
      _ = hammingDist (x + u) ((c + u) + u) := (hammingDist_add_right x (c + u) u).symm
      _ = hammingDist (x + u) c := by rw [BitString.add_cancel_right]
      _ = codeDist S (x + u) := hdist

/-- Triangle inequality for the quotient Hamming seminorm `codeDist S`. -/
theorem codeDist_add_le {n : ℕ} (S : Submodule Bool (Fin n → Bool)) (x y : Fin n → Bool) :
    codeDist S (x + y) ≤ codeDist S x + codeDist S y := by
  obtain ⟨u, hu, hux⟩ := exists_mem_hammingDist_eq_codeDist S x
  obtain ⟨v, hv, hvy⟩ := exists_mem_hammingDist_eq_codeDist S y
  have huv : u + v ∈ S := S.add_mem hu hv
  have hsum : (x + y) + (u + v) = (x + u) + (y + v) := by abel
  calc codeDist S (x + y)
      ≤ hammingDist (x + y) (u + v) := codeDist_le S huv
    _ = hammingNorm ((x + y) + (u + v)) := hammingDist_eq_hammingNorm_add _ _
    _ = hammingNorm ((x + u) + (y + v)) := by rw [hsum]
    _ ≤ hammingNorm (x + u) + hammingNorm (y + v) := hammingNorm_add_le _ _
    _ = hammingDist x u + hammingDist y v := by
        rw [← hammingDist_eq_hammingNorm_add, ← hammingDist_eq_hammingNorm_add]
    _ = codeDist S x + codeDist S y := by rw [hux, hvy]

/-! ### 2. Small-set boundary expansion predicates and basic implications -/

namespace CSSCode

variable {n mX mZ : ℕ}

/-- `Z`-sector **small-set boundary expansion** with radius `β` and rate `γ`: every word `e` at
quotient distance `codeDist C.stabX e ≤ β` from `stabX` satisfies
`γ · codeDist C.stabX e ≤ |hz *ᵥ e|`.

This is the soundness-free expansion criterion used in [AnshuBreuckmannNirkhe2023, §2–§3] to
cluster low-energy states without assuming global local testability (`HasSoundnessZ`). -/
@[expose] def HasSmallSetBoundaryExpansionZ (C : CSSCode n mX mZ) (β : ℕ) (γ : ℝ) : Prop :=
  ∀ e : Fin n → Bool, codeDist C.stabX e ≤ β →
    γ * (codeDist C.stabX e : ℝ) ≤ (hammingNorm (C.hz *ᵥ e) : ℝ)

/-- `X`-sector **small-set boundary expansion** with radius `β` and rate `γ`: every word `e` at
quotient distance `codeDist C.stabZ e ≤ β` from `stabZ` satisfies
`γ · codeDist C.stabZ e ≤ |hx *ᵥ e|`. -/
@[expose] def HasSmallSetBoundaryExpansionX (C : CSSCode n mX mZ) (β : ℕ) (γ : ℝ) : Prop :=
  ∀ e : Fin n → Bool, codeDist C.stabZ e ≤ β →
    γ * (codeDist C.stabZ e : ℝ) ≤ (hammingNorm (C.hx *ᵥ e) : ℝ)

/-- `HasSmallSetBoundaryExpansionZ` is equivalent to the same bound restricted to minimum-weight
`stabX`-coset representatives (`hammingNorm e = codeDist C.stabX e`) of weight at most `β`. -/
theorem hasSmallSetBoundaryExpansionZ_iff_minimalRep (C : CSSCode n mX mZ) (β : ℕ) (γ : ℝ) :
    C.HasSmallSetBoundaryExpansionZ β γ ↔
      ∀ e : Fin n → Bool, hammingNorm e = codeDist C.stabX e → hammingNorm e ≤ β →
        γ * (hammingNorm e : ℝ) ≤ (hammingNorm (C.hz *ᵥ e) : ℝ) := by
  constructor
  · intro h e hmin hwt
    rw [hmin]
    exact h e (hmin ▸ hwt)
  · intro h e hle
    obtain ⟨u, hu, hdist⟩ := exists_mem_hammingDist_eq_codeDist C.stabX e
    let e' := e + u
    have hnorm : hammingNorm e' = codeDist C.stabX e := by
      dsimp only [e']
      rw [← hammingDist_eq_hammingNorm_add, hdist]
    have hcd : codeDist C.stabX e' = codeDist C.stabX e := codeDist_add_mem C.stabX hu
    have hsyn : C.hz *ᵥ e' = C.hz *ᵥ e := by
      dsimp only [e']
      have huZ : C.hz *ᵥ u = 0 := Cslib.Code.mem_parityCheckCode.mp (C.stabX_le_codeZ hu)
      rw [Matrix.mulVec_add, huZ, add_zero]
    have hbound := h e' (hnorm.trans hcd.symm) (hnorm.le.trans hle)
    rwa [hnorm, hsyn] at hbound

/-- `HasSmallSetBoundaryExpansionX` is equivalent to the same bound restricted to minimum-weight
`stabZ`-coset representatives (`hammingNorm e = codeDist C.stabZ e`) of weight at most `β`. -/
theorem hasSmallSetBoundaryExpansionX_iff_minimalRep (C : CSSCode n mX mZ) (β : ℕ) (γ : ℝ) :
    C.HasSmallSetBoundaryExpansionX β γ ↔
      ∀ e : Fin n → Bool, hammingNorm e = codeDist C.stabZ e → hammingNorm e ≤ β →
        γ * (hammingNorm e : ℝ) ≤ (hammingNorm (C.hx *ᵥ e) : ℝ) :=
  C.dual.hasSmallSetBoundaryExpansionZ_iff_minimalRep β γ

/-- `Z`-sector small-set boundary expansion up to `β` with positive rate `γ > 0` implies
`HasDistanceZ (β + 1)`. -/
theorem hasDistanceZ_of_smallSetBoundaryExpansionZ (C : CSSCode n mX mZ) {β : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionZ β γ) (hγ : 0 < γ) :
    C.HasDistanceZ (β + 1) := by
  intro z hz hnot
  have hsyn : C.hz *ᵥ z = 0 := Cslib.Code.mem_parityCheckCode.mp hz
  have hpos : 0 < codeDist C.stabX z := by
    by_contra h0
    have hzero : codeDist C.stabX z = 0 := by omega
    exact hnot ((codeDist_eq_zero_iff C.stabX z).mp hzero)
  have hgt : β < codeDist C.stabX z := by
    by_contra hle
    push Not at hle
    have hbd := hExp z hle
    rw [hsyn, hammingNorm_zero, Nat.cast_zero] at hbd
    have hcd_pos : (0 : ℝ) < (codeDist C.stabX z : ℝ) := Nat.cast_pos.mpr hpos
    nlinarith
  have hle_norm : codeDist C.stabX z ≤ hammingNorm z := by
    calc codeDist C.stabX z ≤ hammingDist z 0 := codeDist_le C.stabX C.stabX.zero_mem
      _ = hammingNorm z := hammingDist_zero_right z
  omega

/-- `X`-sector small-set boundary expansion up to `β` with positive rate `γ > 0` implies
`HasDistanceX (β + 1)`. -/
theorem hasDistanceX_of_smallSetBoundaryExpansionX (C : CSSCode n mX mZ) {β : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionX β γ) (hγ : 0 < γ) :
    C.HasDistanceX (β + 1) :=
  C.dual.hasDistanceZ_of_smallSetBoundaryExpansionZ hExp hγ

/-- Global `Z`-soundness `HasSoundnessZ sZ` together with distance `dZ ≥ 2 β` implies
`Z`-sector small-set boundary expansion `HasSmallSetBoundaryExpansionZ β (sZ · mZ / n)`. -/
theorem hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ (C : CSSCode n mX mZ) {dZ β : ℕ} {sZ : ℝ}
    (hn_pos : 0 < n) (hdZ : C.HasDistanceZ dZ) (hβ : 2 * β ≤ dZ)
    (hS : C.HasSoundnessZ sZ) :
    C.HasSmallSetBoundaryExpansionZ β (sZ * (mZ : ℝ) / (n : ℝ)) := by
  intro e hle
  obtain ⟨u, hu, hdist_u⟩ := exists_mem_hammingDist_eq_codeDist C.stabX e
  have hcd_le : codeDist C.codeZ e ≤ codeDist C.stabX e :=
    (codeDist_le C.codeZ (C.stabX_le_codeZ hu)).trans_eq hdist_u
  have hcd_eq : codeDist C.stabX e = codeDist C.codeZ e := by
    by_contra hne
    obtain ⟨c, hc, hdist_c⟩ := exists_mem_hammingDist_eq_codeDist C.codeZ e
    have hcu_code : c + u ∈ C.codeZ := C.codeZ.add_mem hc (C.stabX_le_codeZ hu)
    have hcu_wt : hammingNorm (c + u) < dZ := by
      have htri := hammingDist_triangle c e u
      rw [hammingDist_comm c e, hdist_c, hdist_u] at htri
      rw [← hammingDist_eq_hammingNorm_add]
      omega
    have hcu_not_stab : c + u ∉ C.stabX := fun hcu_stab => by
      have hc_stab : c ∈ C.stabX := by
        rw [← BitString.add_cancel_right c u]
        exact C.stabX.add_mem hcu_stab hu
      have hge : codeDist C.stabX e ≤ codeDist C.codeZ e :=
        (codeDist_le C.stabX hc_stab).trans_eq hdist_c
      omega
    exact absurd (hdZ (c + u) hcu_code hcu_not_stab) (not_le.mpr hcu_wt)
  rw [hcd_eq]
  have hs := hS e
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hn_r]
  linarith

/-- Global `X`-soundness `HasSoundnessX sX` together with distance `dX ≥ 2 β` implies
`X`-sector small-set boundary expansion `HasSmallSetBoundaryExpansionX β (sX · mX / n)`. -/
theorem hasSmallSetBoundaryExpansionX_of_hasSoundnessX (C : CSSCode n mX mZ) {dX β : ℕ} {sX : ℝ}
    (hn_pos : 0 < n) (hdX : C.HasDistanceX dX) (hβ : 2 * β ≤ dX)
    (hS : C.HasSoundnessX sX) :
    C.HasSmallSetBoundaryExpansionX β (sX * (mX : ℝ) / (n : ℝ)) :=
  C.dual.hasSmallSetBoundaryExpansionZ_of_hasSoundnessZ hn_pos hdX hβ hS

end CSSCode

/-! ### 3. Explicit asymptotic separation between small-set expansion and global soundness -/

/-- The `k × k` binary matrix whose first `k - 1` columns are standard basis vectors and whose
last column is the all-ones vector. Every nonzero vector of weight at most `k / 2` has syndrome
weight at least its own Hamming weight, while the all-ones vector has syndrome weight `1`. -/
@[expose] def soundnessSeparationMatrix (k : ℕ) : Matrix (Fin k) (Fin k) Bool :=
  Matrix.of fun i j => decide (i = j ∨ j.val + 1 = k)

private lemma soundnessSeparationMatrix_mulVec_last {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool) :
    (soundnessSeparationMatrix k *ᵥ x) ⟨k - 1, by omega⟩ = x ⟨k - 1, by omega⟩ := by
  let last : Fin k := ⟨k - 1, by omega⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single last]
  · change decide (last = last ∨ last.val + 1 = k) * x last = x last
    simp only [true_or, decide_true, Bool.mul_eq_and, Bool.true_and]
  · intro j _ hj
    have hne1 : last ≠ j := hj.symm
    have hne2 : j.val + 1 ≠ k := by
      intro h
      exact hj (Fin.ext (by dsimp only [last]; omega))
    change decide (last = j ∨ j.val + 1 = k) * x j = 0
    simp only [hne1, hne2, or_self, decide_false, Bool.mul_eq_and, Bool.false_and,
      Bool.zero_eq_false]
  · intro h; exact absurd (Finset.mem_univ last) h

private lemma soundnessSeparationMatrix_mulVec_of_ne_last {k : ℕ} (hk : 1 ≤ k)
    (x : Fin k → Bool) {i : Fin k} (hi : i ≠ ⟨k - 1, by omega⟩) :
    (soundnessSeparationMatrix k *ᵥ x) i = x i + x ⟨k - 1, by omega⟩ := by
  let last : Fin k := ⟨k - 1, by omega⟩
  rw [Matrix.mulVec, dotProduct]
  have hsupp : ∀ j : Fin k, j ∉ ({i, last} : Finset (Fin k)) →
      soundnessSeparationMatrix k i j * x j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hne2 : j.val + 1 ≠ k := by
      intro h
      exact hj.2 (Fin.ext (by dsimp only [last]; omega))
    change decide (i = j ∨ j.val + 1 = k) * x j = 0
    simp only [Ne.symm hj.1, hne2, or_self, decide_false, Bool.mul_eq_and, Bool.false_and,
      Bool.zero_eq_false]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hsupp j hj),
    Finset.sum_pair hi]
  have hlast : last.val + 1 = k := by dsimp only [last]; omega
  change decide (i = i ∨ i.val + 1 = k) * x i + decide (i = last ∨ last.val + 1 = k) * x last =
    x i + x last
  simp only [true_or, hlast, or_true, decide_true, Bool.mul_eq_and, Bool.true_and]

private lemma soundnessSeparationMatrix_mulVec_eq_self {k : ℕ} (hk : 1 ≤ k) {x : Fin k → Bool}
    (hlast : x ⟨k - 1, by omega⟩ = false) :
    soundnessSeparationMatrix k *ᵥ x = x := by
  ext i
  by_cases hi : i = ⟨k - 1, by omega⟩
  · subst hi; exact soundnessSeparationMatrix_mulVec_last hk x
  · rw [soundnessSeparationMatrix_mulVec_of_ne_last hk x hi, hlast]
    exact Bool.xor_false (x i)

private lemma soundnessSeparationMatrix_mulVec_inj {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (soundnessSeparationMatrix k).mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hlast : x ⟨k - 1, by omega⟩ = false := by
    have h0 := congrFun hx ⟨k - 1, by omega⟩
    rw [Matrix.mulVecLin_apply, soundnessSeparationMatrix_mulVec_last hk x] at h0
    exact h0
  have hself := soundnessSeparationMatrix_mulVec_eq_self hk hlast
  simpa only [Matrix.mulVecLin_apply, hself] using hx

private lemma soundnessSeparationMatrix_hammingNorm_add {k : ℕ} (hk : 1 ≤ k) {x : Fin k → Bool}
    (hlast : x ⟨k - 1, by omega⟩ = true) :
    hammingNorm (soundnessSeparationMatrix k *ᵥ x) + hammingNorm x = k + 1 := by
  let last : Fin k := ⟨k - 1, by omega⟩
  rw [← Cslib.BitString.weight_eq_hammingNorm, ← Cslib.BitString.weight_eq_hammingNorm,
    Cslib.BitString.weight_eq_sum_toNat, Cslib.BitString.weight_eq_sum_toNat,
    ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin k,
      ((soundnessSeparationMatrix k *ᵥ x) i).toNat + (x i).toNat = if i = last then 2 else 1 := by
    intro i
    by_cases hi : i = last
    · subst hi
      rw [ite_eq_left rfl, soundnessSeparationMatrix_mulVec_last hk x, hlast]
      rfl
    · rw [ite_eq_right hi, soundnessSeparationMatrix_mulVec_of_ne_last hk x hi, hlast]
      cases x i <;> rfl
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have hsplit : (∑ i : Fin k, if i = last then 2 else 1) =
      (∑ i ∈ Finset.univ.erase last, 1) + 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => if i = last then 2 else 1)
      (Finset.mem_univ last), ite_eq_left rfl, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
  rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

private lemma soundnessSeparationMatrix_smallSet {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool)
    (hle : hammingNorm x ≤ k / 2) :
    hammingNorm x ≤ hammingNorm (soundnessSeparationMatrix k *ᵥ x) := by
  cases hlast : x ⟨k - 1, by omega⟩
  · rw [soundnessSeparationMatrix_mulVec_eq_self hk hlast]
  · have hsum := soundnessSeparationMatrix_hammingNorm_add hk hlast
    omega

private lemma soundnessSeparationMatrix_allOnes {k : ℕ} (hk : 1 ≤ k) :
    hammingNorm (soundnessSeparationMatrix k *ᵥ (fun _ => true)) = 1 := by
  have hsum := soundnessSeparationMatrix_hammingNorm_add hk (x := fun _ => true) rfl
  have hall : hammingNorm (fun _ : Fin k => true) = k := by
    rw [← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat]
    simp only [Bool.toNat_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  omega

/-- Explicit `2 k`-qubit block CSS code with `hx` acting as `soundnessSeparationMatrix k` on the
second block of `k` qubits and `hz` acting as `soundnessSeparationMatrix k` on the first block of
`k` qubits. This family has `logicalDim = 0` and separates linear-radius small-set boundary
expansion (`β = k / 2 = n / 4`, `γ = 1`) from global constant soundness (`sZ, sX ≤ 2 / k`). -/
@[expose] def soundnessSeparationCSSCode (k : ℕ) : CSSCode (2 * k) k k where
  hx := Matrix.of fun i j =>
    if h : k ≤ j.val then soundnessSeparationMatrix k i ⟨j.val - k, by omega⟩ else false
  hz := Matrix.of fun i j =>
    if h : j.val < k then soundnessSeparationMatrix k i ⟨j.val, h⟩ else false
  orth i j := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun q _ => ?_
    change (if h : k ≤ q.val then soundnessSeparationMatrix k i ⟨q.val - k, by omega⟩ else false) *
      (if h : q.val < k then soundnessSeparationMatrix k j ⟨q.val, h⟩ else false) = 0
    by_cases hq : q.val < k
    · have hnot : ¬ k ≤ q.val := by omega
      simp only [hnot, hq, ↓reduceDIte, Bool.mul_eq_and, Bool.false_and, Bool.zero_eq_false]
    · have hge : k ≤ q.val := by omega
      simp only [hge, hq, ↓reduceDIte, Bool.mul_eq_and, Bool.and_false, Bool.zero_eq_false]

private def splitLeft {k : ℕ} (z : Fin (2 * k) → Bool) : Fin k → Bool :=
  fun i => z ⟨i.val, by omega⟩

private def splitRight {k : ℕ} (z : Fin (2 * k) → Bool) : Fin k → Bool :=
  fun i => z ⟨k + i.val, by omega⟩

/-- Involutive block swap on `Fin (2 * k)` exchanging the first `k` and last `k` coordinates. -/
private def swapBlocks {k : ℕ} : Fin (2 * k) ≃ Fin (2 * k) where
  toFun q := if h : q.val < k then ⟨q.val + k, by omega⟩ else ⟨q.val - k, by omega⟩
  invFun q := if h : q.val < k then ⟨q.val + k, by omega⟩ else ⟨q.val - k, by omega⟩
  left_inv q := by
    by_cases h : q.val < k
    · have h' : ¬ (q.val + k < k) := by omega
      ext
      simp only [h, h', ↓reduceDIte]
      omega
    · have h' : q.val - k < k := by omega
      ext
      simp only [h, h', ↓reduceDIte]
      omega
  right_inv q := by
    by_cases h : q.val < k
    · have h' : ¬ (q.val + k < k) := by omega
      ext
      simp only [h, h', ↓reduceDIte]
      omega
    · have h' : q.val - k < k := by omega
      ext
      simp only [h, h', ↓reduceDIte]
      omega

private def swapVec {k : ℕ} (v : Fin (2 * k) → Bool) : Fin (2 * k) → Bool :=
  fun q => v (swapBlocks q)

private lemma swapVec_involutive {k : ℕ} (v : Fin (2 * k) → Bool) : swapVec (swapVec v) = v := by
  ext q
  change v (swapBlocks (swapBlocks q)) = v q
  have h : swapBlocks (swapBlocks q) = q := swapBlocks.left_inv q
  rw [h]

private lemma swapVec_add {k : ℕ} (u v : Fin (2 * k) → Bool) :
    swapVec (u + v) = swapVec u + swapVec v := rfl

private lemma dotProduct_swapVec {k : ℕ} (u v : Fin (2 * k) → Bool) :
    swapVec u ⬝ᵥ swapVec v = u ⬝ᵥ v :=
  Fintype.sum_equiv swapBlocks _ _ fun _ => rfl

private lemma hammingDist_swapVec {k : ℕ} (u v : Fin (2 * k) → Bool) :
    hammingDist (swapVec u) (swapVec v) = hammingDist u v := by
  simp only [hammingDist_eq_hammingNorm_add, ← swapVec_add, ← Cslib.BitString.weight_eq_hammingNorm,
    Cslib.BitString.weight_eq_sum_toNat]
  exact Fintype.sum_equiv swapBlocks _ _ fun _ => rfl

private lemma soundnessSeparationCSSCode_hz_swapBlocks {k : ℕ} (i : Fin k) (q : Fin (2 * k)) :
    (soundnessSeparationCSSCode k).hz i (swapBlocks q) = (soundnessSeparationCSSCode k).hx i q := by
  by_cases hq : q.val < k
  · have hnot : ¬ (k ≤ q.val) := by omega
    have hnot' : ¬ ((swapBlocks q).val < k) := by fin_index [swapBlocks, Equiv.coe_fn_mk]
    change (if h : (swapBlocks q).val < k then _ else false) =
      if h : k ≤ q.val then _ else false
    simp only [hnot', hnot, ↓reduceDIte]
  · have hge : k ≤ q.val := by omega
    have hlt' : (swapBlocks q).val < k := by fin_index [swapBlocks, Equiv.coe_fn_mk]
    change (if h : (swapBlocks q).val < k then
        soundnessSeparationMatrix k i ⟨(swapBlocks q).val, h⟩ else false) =
      if h : k ≤ q.val then soundnessSeparationMatrix k i ⟨q.val - k, by omega⟩ else false
    simp only [hlt', hge, ↓reduceDIte]
    congr 1
    ext
    simp only [swapBlocks, Equiv.coe_fn_mk, hq, ↓reduceDIte]

private lemma soundnessSeparationCSSCode_hx_mulVec_eq_hz {k : ℕ} (x : Fin (2 * k) → Bool) :
    (soundnessSeparationCSSCode k).hx *ᵥ x = (soundnessSeparationCSSCode k).hz *ᵥ swapVec x := by
  ext i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Fintype.sum_equiv swapBlocks _ _ fun q => ?_
  change (soundnessSeparationCSSCode k).hx i q * x q =
    (soundnessSeparationCSSCode k).hz i (swapBlocks q) * x (swapBlocks (swapBlocks q))
  have h : swapBlocks (swapBlocks q) = q := swapBlocks.left_inv q
  rw [soundnessSeparationCSSCode_hz_swapBlocks, h]

private lemma soundnessSeparationCSSCode_hz_mulVec {k : ℕ} (z : Fin (2 * k) → Bool) :
    (soundnessSeparationCSSCode k).hz *ᵥ z = soundnessSeparationMatrix k *ᵥ splitLeft z := by
  ext i
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hsplit : (∑ q : Fin (2 * k), (soundnessSeparationCSSCode k).hz i q * z q) =
      (∑ q : Fin k, (soundnessSeparationCSSCode k).hz i (Fin.cast (by omega) (Fin.castAdd k q)) *
        z (Fin.cast (by omega) (Fin.castAdd k q))) +
      (∑ q : Fin k, (soundnessSeparationCSSCode k).hz i (Fin.cast (by omega) (Fin.natAdd k q)) *
        z (Fin.cast (by omega) (Fin.natAdd k q))) := by
    rw [← Fintype.sum_equiv (finCongr (show k + k = 2 * k by omega))
      (fun q => (soundnessSeparationCSSCode k).hz i (Fin.cast (by omega) q) *
        z (Fin.cast (by omega) q))
      (fun q => (soundnessSeparationCSSCode k).hz i q * z q) (fun _ => rfl),
      Fin.sum_univ_add]
  rw [hsplit]
  have hR : (∑ q : Fin k,
      (soundnessSeparationCSSCode k).hz i (Fin.cast (by omega) (Fin.natAdd k q)) *
        z (Fin.cast (by omega) (Fin.natAdd k q))) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    have hnot : ¬ ((Fin.cast (show k + k = 2 * k by omega) (Fin.natAdd k q)).val < k) := by
      fin_index
    change (if h : (Fin.cast (by omega) (Fin.natAdd k q)).val < k then _ else false) * _ = 0
    simp only [hnot, ↓reduceDIte, Bool.mul_eq_and, Bool.false_and, Bool.zero_eq_false]
  rw [hR, add_zero]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hlt : (Fin.cast (show k + k = 2 * k by omega) (Fin.castAdd k q)).val < k := by
    fin_index
  change (if h : (Fin.cast (by omega) (Fin.castAdd k q)).val < k then
      soundnessSeparationMatrix k i ⟨(Fin.cast (by omega) (Fin.castAdd k q)).val, h⟩
    else false) * z (Fin.cast (by omega) (Fin.castAdd k q)) =
    soundnessSeparationMatrix k i q * splitLeft z q
  rw [dite_eq_left hlt]
  rfl

private lemma soundnessSeparationCSSCode_mem_codeZ {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 * k) → Bool) :
    z ∈ (soundnessSeparationCSSCode k).codeZ ↔ splitLeft z = 0 := by
  rw [CSSCode.codeZ, Cslib.Code.mem_parityCheckCode, soundnessSeparationCSSCode_hz_mulVec]
  constructor
  · intro h
    exact soundnessSeparationMatrix_mulVec_inj hk
      (by simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_zero] using h)
  · intro h
    rw [h, Matrix.mulVec_zero]

private lemma soundnessSeparationCSSCode_mem_codeX_iff_swap {k : ℕ} (x : Fin (2 * k) → Bool) :
    x ∈ (soundnessSeparationCSSCode k).codeX ↔
      swapVec x ∈ (soundnessSeparationCSSCode k).codeZ := by
  rw [CSSCode.codeX, CSSCode.codeZ, Cslib.Code.mem_parityCheckCode,
    Cslib.Code.mem_parityCheckCode, soundnessSeparationCSSCode_hx_mulVec_eq_hz]

private lemma soundnessSeparationCSSCode_mem_stabX {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 * k) → Bool) :
    z ∈ (soundnessSeparationCSSCode k).stabX ↔ splitLeft z = 0 := by
  rw [CSSCode.stabX, Cslib.BitString.mem_orthogonal]
  constructor
  · intro h
    ext i
    let e_i : Fin (2 * k) → Bool := Pi.single (⟨i.val, by omega⟩ : Fin (2 * k)) true
    have hbasis : e_i ∈ (soundnessSeparationCSSCode k).codeX := by
      rw [soundnessSeparationCSSCode_mem_codeX_iff_swap, soundnessSeparationCSSCode_mem_codeZ hk]
      ext j
      have hne : swapBlocks (⟨j.val, by omega⟩ : Fin (2 * k)) ≠ ⟨i.val, by omega⟩ := by
        fin_index [swapBlocks, Equiv.coe_fn_mk]
      change Pi.single (M := fun _ => Bool) (⟨i.val, by omega⟩ : Fin (2 * k)) true
          (swapBlocks ⟨j.val, by omega⟩) = false
      rw [Pi.single_eq_of_ne hne]
      rfl
    have hdot := h e_i hbasis
    dsimp only [e_i] at hdot
    rw [dotProduct_comm, dotProduct_single] at hdot
    simpa only [Bool.mul_eq_and, Bool.and_true, Pi.zero_apply, Bool.zero_eq_false, splitLeft]
      using hdot
  · intro h x hx
    have hxR : splitLeft (swapVec x) = 0 :=
      (soundnessSeparationCSSCode_mem_codeZ hk _).mp
        ((soundnessSeparationCSSCode_mem_codeX_iff_swap x).mp hx)
    rw [dotProduct]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q.val < k
    · have hz0 : z q = 0 := congrFun h ⟨q.val, hq⟩
      rw [hz0, mul_zero]
    · have hx0 : x q = 0 := by
        have h1 := congrFun hxR ⟨q.val - k, by omega⟩
        have hsw : swapBlocks (⟨q.val - k, by omega⟩ : Fin (2 * k)) = q := by
          ext
          simp only [swapBlocks, Equiv.coe_fn_mk, show q.val - k < k by omega, ↓reduceDIte]
          omega
        simpa only [splitLeft, swapVec, hsw, Pi.zero_apply] using h1
      rw [hx0, zero_mul]

private lemma soundnessSeparationCSSCode_mem_stabZ_iff_swap {k : ℕ} (x : Fin (2 * k) → Bool) :
    x ∈ (soundnessSeparationCSSCode k).stabZ ↔
      swapVec x ∈ (soundnessSeparationCSSCode k).stabX := by
  rw [CSSCode.stabZ, CSSCode.stabX, Cslib.BitString.mem_orthogonal, Cslib.BitString.mem_orthogonal]
  constructor
  · intro h v hv
    have h' := h (swapVec v) ((soundnessSeparationCSSCode_mem_codeX_iff_swap v).mp hv)
    have hsw := dotProduct_swapVec (swapVec v) x
    rw [swapVec_involutive] at hsw
    exact hsw.trans h'
  · intro h v hv
    have hv' : swapVec v ∈ (soundnessSeparationCSSCode k).codeX := by
      rw [soundnessSeparationCSSCode_mem_codeX_iff_swap, swapVec_involutive]
      exact hv
    have h' := h (swapVec v) hv'
    rwa [dotProduct_swapVec] at h'

private lemma hammingNorm_eq_splitLeft_add_splitRight {k : ℕ} (v : Fin (2 * k) → Bool) :
    hammingNorm v = hammingNorm (splitLeft v) + hammingNorm (splitRight v) := by
  rw [← Cslib.BitString.weight_eq_hammingNorm, ← Cslib.BitString.weight_eq_hammingNorm,
    ← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat,
    Cslib.BitString.weight_eq_sum_toNat, Cslib.BitString.weight_eq_sum_toNat]
  rw [← Fintype.sum_equiv (finCongr (show k + k = 2 * k by omega))
    (fun q => (v (Fin.cast (by omega) q)).toNat) (fun q => (v q).toNat) (fun _ => rfl),
    Fin.sum_univ_add]
  rfl

private lemma soundnessSeparationCSSCode_codeDist_stabX {k : ℕ} (hk : 1 ≤ k)
    (z : Fin (2 * k) → Bool) :
    codeDist (soundnessSeparationCSSCode k).stabX z = hammingNorm (splitLeft z) := by
  apply le_antisymm
  · let u : Fin (2 * k) → Bool := fun q => if q.val < k then false else z q
    have hu : u ∈ (soundnessSeparationCSSCode k).stabX := by
      rw [soundnessSeparationCSSCode_mem_stabX hk]
      ext i
      change (if i.val < k then false else z ⟨i.val, by omega⟩) = false
      simp only [i.isLt, ↓reduceIte]
    have hdist : hammingDist z u = hammingNorm (splitLeft z) := by
      rw [hammingDist_eq_hammingNorm_add, hammingNorm_eq_splitLeft_add_splitRight]
      have hL : splitLeft (z + u) = splitLeft z := by
        ext i
        change z ⟨i.val, by omega⟩ + (if i.val < k then false else z ⟨i.val, by omega⟩) =
          z ⟨i.val, by omega⟩
        simp only [i.isLt, ↓reduceIte]
        exact Bool.xor_false _
      have hR : splitRight (z + u) = 0 := by
        ext i
        change z ⟨k + i.val, by omega⟩ +
          (if k + i.val < k then false else z ⟨k + i.val, by omega⟩) = false
        have hnot : ¬ (k + i.val < k) := by omega
        simp only [hnot, ↓reduceIte]
        exact Bool.xor_self _
      rw [hL, hR, hammingNorm_zero, add_zero]
    exact (codeDist_le _ hu).trans_eq hdist
  · obtain ⟨u, hu, hdist⟩ :=
      exists_mem_hammingDist_eq_codeDist (soundnessSeparationCSSCode k).stabX z
    have huL : splitLeft u = 0 := (soundnessSeparationCSSCode_mem_stabX hk u).mp hu
    have hL : splitLeft (z + u) = splitLeft z := by
      ext i
      change z ⟨i.val, by omega⟩ + splitLeft u i = splitLeft z i
      rw [huL, Pi.zero_apply]
      exact Bool.xor_false _
    rw [← hdist, hammingDist_eq_hammingNorm_add, hammingNorm_eq_splitLeft_add_splitRight, hL]
    exact Nat.le_add_right _ _

private lemma codeDist_swap_eq {k : ℕ}
    {S T : Submodule Bool (Fin (2 * k) → Bool)}
    (hST : ∀ v, v ∈ S ↔ swapVec v ∈ T) (x : Fin (2 * k) → Bool) :
    codeDist S x = codeDist T (swapVec x) := by
  apply le_antisymm
  · obtain ⟨t, ht, hdist⟩ := exists_mem_hammingDist_eq_codeDist T (swapVec x)
    have hs : swapVec t ∈ S := (hST _).mpr (by rwa [swapVec_involutive])
    calc codeDist S x ≤ hammingDist x (swapVec t) := codeDist_le S hs
      _ = hammingDist (swapVec x) t := by
        rw [← hammingDist_swapVec, swapVec_involutive]
      _ = codeDist T (swapVec x) := hdist
  · obtain ⟨s, hs, hdist⟩ := exists_mem_hammingDist_eq_codeDist S x
    calc codeDist T (swapVec x) ≤ hammingDist (swapVec x) (swapVec s) :=
        codeDist_le T ((hST s).mp hs)
      _ = hammingDist x s := hammingDist_swapVec x s
      _ = codeDist S x := hdist

/-- `soundnessSeparationCSSCode k` satisfies `Z`-sector small-set boundary expansion at linear
radius `k / 2 = n / 4` and unit expansion rate `1`. -/
theorem soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ {k : ℕ} :
    (soundnessSeparationCSSCode k).HasSmallSetBoundaryExpansionZ (k / 2) 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro e _
    have he : e = 0 := funext fun i => Fin.elim0 i
    have hcd : codeDist (soundnessSeparationCSSCode 0).stabX e = 0 := by
      rw [he]
      exact Nat.eq_zero_of_le_zero
        ((codeDist_le _ (Submodule.zero_mem _)).trans_eq (hammingDist_self _))
    rw [hcd]
    simp only [Nat.cast_zero, mul_zero, Nat.cast_nonneg]
  · intro e hle
    rw [soundnessSeparationCSSCode_codeDist_stabX hk] at hle ⊢
    rw [one_mul, soundnessSeparationCSSCode_hz_mulVec]
    exact_mod_cast soundnessSeparationMatrix_smallSet hk (splitLeft e) hle

/-- `soundnessSeparationCSSCode k` satisfies `X`-sector small-set boundary expansion at linear
radius `k / 2 = n / 4` and unit expansion rate `1`. -/
theorem soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionX {k : ℕ} :
    (soundnessSeparationCSSCode k).HasSmallSetBoundaryExpansionX (k / 2) 1 := by
  intro e hle
  rw [codeDist_swap_eq soundnessSeparationCSSCode_mem_stabZ_iff_swap] at hle ⊢
  rw [soundnessSeparationCSSCode_hx_mulVec_eq_hz]
  exact soundnessSeparationCSSCode_hasSmallSetBoundaryExpansionZ (swapVec e) hle

/-- Any global `Z`-soundness parameter of `soundnessSeparationCSSCode k` satisfies `sZ ≤ 2 / k`. -/
theorem soundnessSeparationCSSCode_soundnessZ_le {k : ℕ} (hk : 1 ≤ k) {sZ : ℝ}
    (hS : (soundnessSeparationCSSCode k).HasSoundnessZ sZ) :
    sZ ≤ 2 / (k : ℝ) := by
  let zStar : Fin (2 * k) → Bool := fun q => decide (q.val < k)
  have hcodeEq : (soundnessSeparationCSSCode k).codeZ = (soundnessSeparationCSSCode k).stabX := by
    ext z
    rw [soundnessSeparationCSSCode_mem_codeZ hk, soundnessSeparationCSSCode_mem_stabX hk]
  have hL : splitLeft zStar = fun _ => true := by
    ext i
    change decide (i.val < k) = true
    exact decide_eq_true i.isLt
  have hcd : codeDist (soundnessSeparationCSSCode k).codeZ zStar = k := by
    rw [hcodeEq, soundnessSeparationCSSCode_codeDist_stabX hk, hL,
      ← Cslib.BitString.weight_eq_hammingNorm, Cslib.BitString.weight_eq_sum_toNat]
    simp only [Bool.toNat_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hsyn : hammingNorm ((soundnessSeparationCSSCode k).hz *ᵥ zStar) = 1 := by
    rw [soundnessSeparationCSSCode_hz_mulVec, hL]
    exact soundnessSeparationMatrix_allOnes hk
  have hbd := hS zStar
  rw [hcd, hsyn] at hbd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [le_div_iff₀ hk_pos]
  cast_nlinarith

/-- Any global `X`-soundness parameter of `soundnessSeparationCSSCode k` satisfies `sX ≤ 2 / k`. -/
theorem soundnessSeparationCSSCode_soundnessX_le {k : ℕ} (hk : 1 ≤ k) {sX : ℝ}
    (hS : (soundnessSeparationCSSCode k).HasSoundnessX sX) :
    sX ≤ 2 / (k : ℝ) := by
  refine soundnessSeparationCSSCode_soundnessZ_le hk (sZ := sX) fun z => ?_
  have hx := hS (swapVec z)
  rw [codeDist_swap_eq soundnessSeparationCSSCode_mem_codeX_iff_swap,
    soundnessSeparationCSSCode_hx_mulVec_eq_hz, swapVec_involutive] at hx
  exact hx

/-! ### 4. Soundness-free low-syndrome Markov concentration and ABN22 clustering -/

namespace CSSCode

variable {n mX mZ : ℕ}

/-- The set of `Z`-basis strings whose `Z`-syndrome weight is at most `τ`. -/
@[expose] noncomputable def lowSyndromeSetZ (C : CSSCode n mX mZ) (τ : ℝ) :
    Finset (Fin n → Bool) :=
  letI := Classical.decPred fun z : Fin n → Bool => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ
  Finset.univ.filter fun z => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ

/-- The set of `X`-basis strings whose `X`-syndrome weight is at most `τ`. -/
@[expose] noncomputable def lowSyndromeSetX (C : CSSCode n mX mZ) (τ : ℝ) :
    Finset (Fin n → Bool) :=
  letI := Classical.decPred fun x : Fin n → Bool => (hammingNorm (C.hx *ᵥ x) : ℝ) ≤ τ
  Finset.univ.filter fun x => (hammingNorm (C.hx *ᵥ x) : ℝ) ≤ τ

/-- Membership characterization for `lowSyndromeSetZ`. -/
theorem mem_lowSyndromeSetZ (C : CSSCode n mX mZ) (τ : ℝ) (z : Fin n → Bool) :
    z ∈ C.lowSyndromeSetZ τ ↔ (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ := by
  let _ := Classical.decPred fun z : Fin n → Bool => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ
  simp only [lowSyndromeSetZ, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `lowSyndromeSetX`. -/
theorem mem_lowSyndromeSetX (C : CSSCode n mX mZ) (τ : ℝ) (x : Fin n → Bool) :
    x ∈ C.lowSyndromeSetX τ ↔ (hammingNorm (C.hx *ᵥ x) : ℝ) ≤ τ :=
  C.dual.mem_lowSyndromeSetZ τ x

/-- **Soundness-free Markov concentration (`Z`-basis):** for any `τ > 0` and any density matrix `ρ`,
the `Z`-basis probability mass on `lowSyndromeSetZ τ` is at least
`1 - (mX + mZ) · Tr(H ρ) / τ` (requiring no `CSSCode.HasSoundnessZ`). -/
theorem one_sub_le_sum_diagProbZ_lowSyndromeSetZ (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {τ : ℝ} (hτ : 0 < τ) :
    1 - ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / τ ≤
      ∑ z ∈ C.lowSyndromeSetZ τ, diagProbZ ρ z := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Bool))
    (fun z => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ) (diagProbZ ρ)
  rw [sum_diagProbZ_eq_one hρ] at hsplit
  have hset : C.lowSyndromeSetZ τ =
      Finset.univ.filter fun z => (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ := by
    ext z
    rw [mem_lowSyndromeSetZ, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have htail :
      ∑ z ∈ Finset.univ.filter (fun z => ¬ (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ), diagProbZ ρ z ≤
        ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / τ := by
    rw [le_div_iff₀ hτ, Finset.sum_mul]
    have hstep1 :
        ∑ z ∈ Finset.univ.filter (fun z => ¬ (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ),
            diagProbZ ρ z * τ ≤
          ∑ z ∈ Finset.univ.filter (fun z => ¬ (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ),
            diagProbZ ρ z * (hammingNorm (C.hz *ᵥ z) : ℝ) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hgt : τ < (hammingNorm (C.hz *ᵥ z) : ℝ) := not_le.mp (Finset.mem_filter.mp hz).2
      exact mul_le_mul_of_nonneg_left hgt.le (diagProbZ_nonneg hρ z)
    have hstep2 :
        ∑ z ∈ Finset.univ.filter (fun z => ¬ (hammingNorm (C.hz *ᵥ z) : ℝ) ≤ τ),
            diagProbZ ρ z * (hammingNorm (C.hz *ᵥ z) : ℝ) ≤
          ∑ z : Fin n → Bool, diagProbZ ρ z * (hammingNorm (C.hz *ᵥ z) : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun z =>
        mul_nonneg (diagProbZ_nonneg hρ z) (Nat.cast_nonneg _)
    have hXnn : 0 ≤ ∑ x : Fin n → Bool, diagProbX ρ x * (hammingNorm (C.hx *ᵥ x) : ℝ) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (diagProbX_nonneg hρ x) (Nat.cast_nonneg _)
    rw [C.energy_eq_expected_syndrome hρ]
    linarith
  rw [hset]
  linarith

/-- **Soundness-free Markov concentration (`X`-basis):** for any `τ > 0` and any density matrix `ρ`,
the `X`-basis probability mass on `lowSyndromeSetX τ` is at least
`1 - (mX + mZ) · Tr(H ρ) / τ` (requiring no `CSSCode.HasSoundnessX`). -/
theorem one_sub_le_sum_diagProbX_lowSyndromeSetX (C : CSSCode n mX mZ)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {τ : ℝ} (hτ : 0 < τ) :
    1 - ((mX + mZ : ℕ) : ℝ) * C.toCheckHamiltonian.energy ρ / τ ≤
      ∑ x ∈ C.lowSyndromeSetX τ, diagProbX ρ x := by
  have h := C.dual.one_sub_le_sum_diagProbZ_lowSyndromeSetZ
    (isDensityMatrix_hadamardN_conj hρ) hτ
  rw [C.energy_dual_hadamardN_conj hρ, Nat.add_comm mZ mX] at h
  exact h

/-- Forbidden quotient-distance gap `(r, β]` between any two low-syndrome strings under
`HasSmallSetBoundaryExpansionZ β γ`. -/
private theorem lowSyndrome_codeDist_gap (C : CSSCode n mX mZ) {β r : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionZ β γ) (hγ : 0 < γ)
    {z₁ z₂ : Fin n → Bool}
    (hz₁ : z₁ ∈ C.lowSyndromeSetZ (γ * (r : ℝ) / 2))
    (hz₂ : z₂ ∈ C.lowSyndromeSetZ (γ * (r : ℝ) / 2))
    (hle : codeDist C.stabX (z₁ + z₂) ≤ β) :
    codeDist C.stabX (z₁ + z₂) ≤ r := by
  have h1 := (C.mem_lowSyndromeSetZ _ z₁).mp hz₁
  have h2 := (C.mem_lowSyndromeSetZ _ z₂).mp hz₂
  have htri_nat : hammingNorm (C.hz *ᵥ (z₁ + z₂)) ≤
      hammingNorm (C.hz *ᵥ z₁) + hammingNorm (C.hz *ᵥ z₂) := by
    rw [Matrix.mulVec_add]
    exact hammingNorm_add_le _ _
  have htri : (hammingNorm (C.hz *ᵥ (z₁ + z₂)) : ℝ) ≤ γ * (r : ℝ) := by
    cast_linarith
  have hbd := hExp (z₁ + z₂) hle
  have hle_r : (codeDist C.stabX (z₁ + z₂) : ℝ) ≤ (r : ℝ) := by nlinarith
  exact_mod_cast hle_r

/-- **ABN22 Soundness-Free Low-Syndrome Clustering Theorem (`Z`-basis):**
Following [AnshuBreuckmannNirkhe2023, §2–§3], if `C` satisfies `HasSmallSetBoundaryExpansionZ β γ`
with `0 < γ` and `2 r ≤ β`, then the low-syndrome set `lowSyndromeSetZ (γ · r / 2)` admits an
exact partition into `T > 0` pairwise disjoint clusters `K : Fin T → Finset (Fin n → Bool)` such
that:
1. `Finset.univ.biUnion K = C.lowSyndromeSetZ (γ * r / 2)`;
2. distinct clusters are pairwise separated by Hamming distance strictly greater than `β`;
3. every cluster has cardinality at most `Nat.card C.stabX · |B_H(n, r)|`. -/
theorem exists_smallSet_clustersZ (C : CSSCode n mX mZ) {β r : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionZ β γ) (hγ : 0 < γ) (hr : 2 * r ≤ β) :
    ∃ (T : ℕ) (K : Fin T → Finset (Fin n → Bool)),
      0 < T ∧
      Finset.univ.biUnion K = C.lowSyndromeSetZ (γ * (r : ℝ) / 2) ∧
      (∀ i j : Fin T, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ i j : Fin T, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, β < hammingDist x y) ∧
      (∀ i : Fin T, #(K i) ≤ Nat.card C.stabX * #{e : Fin n → Bool | hammingNorm e ≤ r}) := by
  classical
  let L : Finset (Fin n → Bool) := C.lowSyndromeSetZ (γ * (r : ℝ) / 2)
  have htrans : ∀ z₁ ∈ L, ∀ z₂ ∈ L, ∀ z₃ ∈ L,
      codeDist C.stabX (z₁ + z₂) ≤ r → codeDist C.stabX (z₂ + z₃) ≤ r →
      codeDist C.stabX (z₁ + z₃) ≤ r := by
    intro z₁ hz₁ z₂ _ z₃ hz₃ h12 h23
    have hsum : z₁ + z₃ = (z₁ + z₂) + (z₂ + z₃) := by
      have h : (z₁ + z₂) + (z₂ + z₃) = (z₁ + z₃) + (z₂ + z₂) := by abel
      rw [h, BitString.add_self, add_zero]
    exact C.lowSyndrome_codeDist_gap hExp hγ hz₁ hz₃
      (hsum ▸ (codeDist_add_le C.stabX _ _).trans (by omega))
  let cl : (Fin n → Bool) → Finset (Fin n → Bool) :=
    fun z => L.filter fun w => codeDist C.stabX (z + w) ≤ r
  have hmem_self : ∀ z ∈ L, z ∈ cl z := fun z hz =>
    Finset.mem_filter.mpr ⟨hz, by
      rw [BitString.add_self, (codeDist_eq_zero_iff C.stabX 0).mpr C.stabX.zero_mem]
      exact Nat.zero_le r⟩
  have hcl_eq : ∀ z₁ ∈ L, ∀ z₂ ∈ L, codeDist C.stabX (z₁ + z₂) ≤ r → cl z₁ = cl z₂ := by
    intro z₁ hz₁ z₂ hz₂ h12
    ext w
    simp only [cl, Finset.mem_filter]
    exact ⟨fun ⟨hw, h1w⟩ => ⟨hw, htrans z₂ hz₂ z₁ hz₁ w hw (by rwa [add_comm]) h1w⟩,
      fun ⟨hw, h2w⟩ => ⟨hw, htrans z₁ hz₁ z₂ hz₂ w hw h12 h2w⟩⟩
  let classes : Finset (Finset (Fin n → Bool)) := L.image cl
  have h0L : (0 : Fin n → Bool) ∈ L := by
    rw [C.mem_lowSyndromeSetZ, Matrix.mulVec_zero, hammingNorm_zero, Nat.cast_zero]
    positivity
  let e : Fin #classes ≃ classes := (Fintype.equivFinOfCardEq (Fintype.card_coe classes)).symm
  let K : Fin #classes → Finset (Fin n → Bool) := fun i => (e i).val
  have hK_mem : ∀ i : Fin #classes, ∃ z ∈ L, K i = cl z := fun i => by
    obtain ⟨z, hz, hcl⟩ := Finset.mem_image.mp (e i).property
    exact ⟨z, hz, hcl.symm⟩
  have hsep : ∀ i j : Fin #classes, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, β < hammingDist x y := by
    intro i j hij x hx y hy
    obtain ⟨zi, hzi, hKi⟩ := hK_mem i
    obtain ⟨zj, hzj, hKj⟩ := hK_mem j
    rw [hKi] at hx
    rw [hKj] at hy
    obtain ⟨hxL, hix⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyL, hjy⟩ := Finset.mem_filter.mp hy
    by_contra hle
    push Not at hle
    have hcd_le : codeDist C.stabX (x + y) ≤ β :=
      (codeDist_le _ C.stabX.zero_mem).trans_eq
        ((hammingDist_zero_right _).trans (hammingDist_eq_hammingNorm_add x y).symm) |>.trans hle
    have hxy := C.lowSyndrome_codeDist_gap hExp hγ hxL hyL hcd_le
    have hij_rel := htrans zi hzi y hyL zj hzj (htrans zi hzi x hxL y hyL hix hxy)
      (by rwa [add_comm])
    have hK_eq : K i = K j := by rw [hKi, hKj, hcl_eq zi hzi zj hzj hij_rel]
    exact hij (e.injective (Subtype.ext hK_eq))
  refine ⟨#classes, K, Finset.card_pos.mpr ⟨cl 0, Finset.mem_image.mpr ⟨0, h0L, rfl⟩⟩, ?_, ?_,
    hsep, ?_⟩
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hzi⟩ => ?_, fun hz => ?_⟩
    · obtain ⟨_, _, hKi⟩ := hK_mem i
      rw [hKi] at hzi
      exact (Finset.mem_filter.mp hzi).1
    · have hcl_mem : cl z ∈ classes := Finset.mem_image.mpr ⟨z, hz, rfl⟩
      refine ⟨e.symm ⟨cl z, hcl_mem⟩, ?_⟩
      have heval : K (e.symm ⟨cl z, hcl_mem⟩) = cl z :=
        congrArg Subtype.val (e.apply_symm_apply ⟨cl z, hcl_mem⟩)
      rw [heval]
      exact hmem_self z hz
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hlt := hsep i j hij x hxi x hxj
    rw [hammingDist_self] at hlt
    omega
  · intro i
    obtain ⟨z₀, _, hKi⟩ := hK_mem i
    refine (Finset.card_le_card fun w hw => ?_).trans (C.card_clusterZ_le r z₀)
    rw [hKi] at hw
    obtain ⟨u, hu, hdist⟩ := (codeDist_le_iff _ _ _).mp (Finset.mem_filter.mp hw).2
    rw [C.mem_clusterZ]
    refine ⟨u, hu, ?_⟩
    have heq : hammingDist w (z₀ + u) = hammingDist (z₀ + w) u := by
      rw [hammingDist_eq_hammingNorm_add, hammingDist_eq_hammingNorm_add]
      congr 1
      abel
    rwa [heq]

/-- **ABN22 Soundness-Free Low-Syndrome Clustering Theorem (`X`-basis):**
Exact `X`-dual of `exists_smallSet_clustersZ`. -/
theorem exists_smallSet_clustersX (C : CSSCode n mX mZ) {β r : ℕ} {γ : ℝ}
    (hExp : C.HasSmallSetBoundaryExpansionX β γ) (hγ : 0 < γ) (hr : 2 * r ≤ β) :
    ∃ (T : ℕ) (K : Fin T → Finset (Fin n → Bool)),
      0 < T ∧
      Finset.univ.biUnion K = C.lowSyndromeSetX (γ * (r : ℝ) / 2) ∧
      (∀ i j : Fin T, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ i j : Fin T, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, β < hammingDist x y) ∧
      (∀ i : Fin T, #(K i) ≤ Nat.card C.stabZ * #{e : Fin n → Bool | hammingNorm e ≤ r}) :=
  C.dual.exists_smallSet_clustersZ hExp hγ hr

end CSSCode

end Cslib.Quantum

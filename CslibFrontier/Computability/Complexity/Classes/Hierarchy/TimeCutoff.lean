/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Cutoff
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Tactic.EncLen

/-!
# The cutoff diagonal in time `O(T + poly(ℓ) · J log J)`

With the universal machine running a fixed machine for `t` steps within time `O(t log t)`
(`Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`), the diagonal below a cutoff
`Cslib.Complexity.cutDiagonal ℓ J` of `Hierarchy.Cutoff` is computable within time and space

`O(n + T n + (ℓ n + 1) ^ k * (J n + 1) * (log (J n + 1) + 1))`

on inputs of length `n` (`Cslib.Complexity.exists_computableInO_cutDiagonal`), for an absolute
constant `k`, when the cutoff `ℓ` and the clock `J` are computed within time and space `O(T n)`.
The clock is priced separately: it need not be time-constructible within `O(J n)`. A description
of fewer than `ℓ n` bits decodes to a description of encoded length polynomial in `ℓ n`, so the
overhead of the universal machine, polynomial in that length, is a polynomial in `ℓ n`; the
symbols are bits. The comparison of the length of the description with the cutoff, both in
binary, is within `O(n + ℓ n)`.

## Main results

* `Cslib.Complexity.exists_computableInO_cutDiagonal`: the diagonal below a cutoff within time
  `O(n + T n + (ℓ n + 1) ^ k * J n * log J n)`.
* `Cslib.Complexity.exists_DTIME_ssubset_DTIME_of_cutoff`: the time hierarchy theorem for a clock
  and a cutoff.
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter

namespace Diagonal

/-- The test of the diagonal is within linear time and space. The comparison costs the length of
its first argument times the total length, so the constant `[eBit true]` is put first. (The
quadratic `Cslib.Complexity.Diagonal.computableInO_verdict` puts the result first.) -/
theorem computableInO_verdict_linear :
    ComputableInOWithOutput verdict eOut encBool (fun r => (eOut r).length) fun r =>
      (eOut r).length := by
  have heq := (ComputableInOWithOutput.eq (encList encUnary)).comp
    ((ComputableInOWithOutput.const (encMid := encList encUnary) [eBit true]).prod
      (ComputableInOWithOutput.fst (encList encUnary) encBool))
  have hfin := (ComputableInDegree.of_finite (encIn := encProd encBool encBool)
    (encMid := encBool) fun q : Bool × Bool => !(q.1 && q.2)).inO_one
  refine ((hfin.comp ((ComputableInOWithOutput.snd (encList encUnary) encBool).prod heq)).mono 64
    (fun r => ?_) fun r => ?_).of_enc_eq fun r => ?_
  rotate_left 2
  · simp only [verdict, Function.comp_apply, encBool_apply, List.cons.injEq, and_true]
    rw [decide_eq_decide.mpr eq_comm]
  all_goals
    have h₁ := length_le_encProd_left (encList encUnary) encBool r
    enc_len [Function.comp_apply, show eBit true = 1 from rfl] at h₁ ⊢

/-- The numeric core of the resources of the diagonal below a cutoff `ℓ` with the `O(t log t)`
universal machine, for the exponent `E` of its overhead and `k = dd + e * E + 1`: for an input of
length `n` with a framed description of `L < ℓ` bits, a clock computed in time `T`, a decoding
time `A` of degree `dd` in `L + 1`, a decoded description of encoded length `D` of degree `e` in
`L + 1`, symbols of size `M ≤ 1` and an encoded universal input of length `I`, everything is within
`K * (n + T + (ℓ + 1) ^ k * Y + 1)` for the clock term `Y = (J + 1) * (log (J + 1) + 1)`. -/
private theorem cutoffBounds_aux (E dd e ce : ℕ) (hE : 1 ≤ E) : ∃ K, ∀ {n T ℓ L A D M J I : ℕ},
    L < ℓ → A ≤ (L + 1) ^ dd → D ≤ ce * (L + 1) ^ e → M ≤ 1 →
    I ≤ 2 * D + 1 + (2 * (3 * n) + 1 + J) →
    n + A + (n + T) + (I + (D + M + 2) ^ E * ((J + 1) * (Nat.log 2 (J + 1) + 1))) ≤
      K * (n + T + (ℓ + 1) ^ (dd + e * E + 1) * ((J + 1) * (Nat.log 2 (J + 1) + 1)) + 1) := by
  refine ⟨2 * ce + (ce + 3) ^ E + 12, fun {n T ℓ L A D M J I} hL hA hD hM hI => ?_⟩
  set ℓ' := ℓ + 1 with hℓ'
  set Y := (J + 1) * (Nat.log 2 (J + 1) + 1) with hY
  set V := ℓ' ^ (dd + e * E + 1) * Y with hV
  have hℓ1 : 1 ≤ ℓ' := Nat.le_add_left _ _
  have hLℓ : L + 1 ≤ ℓ' := by omega
  have hY1 : 1 ≤ Y := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hJY : J + 1 ≤ Y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hΛV : ℓ' ^ (dd + e * E + 1) ≤ V := Nat.le_mul_of_pos_right _ hY1
  have hYV : Y ≤ V := Nat.le_mul_of_pos_left _ (Nat.pow_pos hℓ1)
  have hA' : A ≤ V :=
    hA.trans (((Nat.pow_le_pow_left hLℓ dd).trans
      (Nat.pow_le_pow_right hℓ1 (by omega))).trans hΛV)
  have hpowe : ℓ' ^ e ≤ ℓ' ^ (e * E) := Nat.pow_le_pow_right hℓ1 (Nat.le_mul_of_pos_right _ hE)
  have hD' : D ≤ ce * V :=
    hD.trans (Nat.mul_le_mul_left _ (((Nat.pow_le_pow_left hLℓ e).trans hpowe).trans
      ((Nat.pow_le_pow_right hℓ1 (by omega)).trans hΛV)))
  have hB : (D + M + 2) ^ E * Y ≤ (ce + 3) ^ E * V := by
    have h₁ : D + M + 2 ≤ (ce + 3) * ℓ' ^ e := by
      have := Nat.mul_le_mul_left ce (Nat.pow_le_pow_left hLℓ e)
      have : 1 ≤ ℓ' ^ e := Nat.one_le_pow _ _ hℓ1
      have e₁ : (ce + 3) * ℓ' ^ e = ce * ℓ' ^ e + 3 * ℓ' ^ e := by ring
      omega
    calc (D + M + 2) ^ E * Y ≤ ((ce + 3) * ℓ' ^ e) ^ E * Y :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ E)
      _ = (ce + 3) ^ E * (ℓ' ^ (e * E) * Y) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (ce + 3) ^ E * V := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hℓ1 (by omega)))
  have hD2 : ce * V ≤ ce * (n + T + V + 1) := Nat.mul_le_mul_left _ (by omega)
  have hC : (ce + 3) ^ E * V ≤ (ce + 3) ^ E * (n + T + V + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have e₁ : (2 * ce + (ce + 3) ^ E + 12) * (n + T + V + 1) = 2 * (ce * (n + T + V + 1)) +
      (ce + 3) ^ E * (n + T + V + 1) + 12 * (n + T + V + 1) := by ring
  rw [e₁]
  omega

end Diagonal

open Diagonal in
/-- **The diagonal below a cutoff in time `O(n + T + poly(ℓ) · J log J)`.** There is an absolute
constant `k` such that, for every cutoff `ℓ` and clock `J` computed in binary within time and space
`O(T n)` from words of length `n`, the diagonal below the cutoff is computable within time and
space `O(n + T n + (ℓ n + 1) ^ k * (J n + 1) * (log (J n + 1) + 1))` on inputs of length `n`. It
charges the comparison with the cutoff, decoding, the symbols, the clock, the `O(t log t)`
universal run and the test. -/
theorem exists_computableInO_cutDiagonal : ∃ k, ∀ {ℓ J T : ℕ → ℕ},
    ComputableInOWithOutput (fun x : List Bool => ℓ x.length) encBits encNat (fun x => T x.length)
      (fun x => T x.length) →
    ComputableInOWithOutput (fun x : List Bool => J x.length) encBits encNat (fun x => T x.length)
      (fun x => T x.length) →
    ComputableInOWithOutput (cutDiagonal ℓ J) encBits encBool
      (fun x => x.length + T x.length + (ℓ x.length + 1) ^ k *
        ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)))
      fun x => x.length + T x.length + (ℓ x.length + 1) ^ k *
        ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)) := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨ce, hce⟩ := hdec.2
  obtain ⟨K, hK⟩ := cutoffBounds_aux 6 dd ed ce (by norm_num)
  refine ⟨dd + ed * 6 + 1, fun {ℓ J T} hℓ hJ => ?_⟩
  have hu : ComputableInOWithOutput undelimit encBits encBits (fun x => x.length) fun x =>
    x.length :=
    ComputableInOWithOutput.of_linear (.of_undelimit fun _ => rfl)
  have hdesc := hdec.inO.comp hu
  have hsym := Universal.computableInO_map_eBit
  have hU := computableInO_universal_nlogn.comp (hdesc.prod (hsym.prod hJ))
  have hlen : ComputableInOWithOutput (fun x : List Bool => (undelimit x).length) encBits encNat
      (fun x => x.length) fun x => x.length := (ComputableInOWithOutput.lengthNat).comp_linear hu
  have hlt := (ComputableInPolyTime.natPair_inO ComputableInPolyTime.binary_lt).comp
    (hlen.prod hℓ)
  have h := hlt.ite (computableInO_verdict_linear.comp hU)
    (ComputableInOWithOutput.const (encMid := encBool) false)
  obtain ⟨cO, hcO⟩ := hU.length_le
  have hbound (x : List Bool) (hs : (undelimit x).length < ℓ x.length) :
      x.length + ((undelimit x).length + 1) ^ dd + (x.length + T x.length) +
          ((eIn (decodeDesc (undelimit x), x.map eBit, J x.length)).length +
            (descLen (decodeDesc (undelimit x)) + listMax id (x.map eBit) + 2) ^ 6 *
              ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1))) ≤
        K * (x.length + T x.length + (ℓ x.length + 1) ^ (dd + ed * 6 + 1) *
          ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)) + 1) := by
    have hN := length_encList_map_eBit_le x
    have hJ := length_encNat_le_self (J x.length)
    refine hK hs le_rfl (hce _) (listMax_le fun a ha => ?_) ?_
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      cases b <;> decide
    · enc_len [descLen]
  refine (h.mono ((K + 1) * (cO + 1) + 2) (fun x => ?_) fun x => ?_).of_enc_eq
    (g := cutDiagonal ℓ J) fun x => ?_
  rotate_left 2
  · simp only [cutDiagonal, clockedDiagonal, Function.comp_apply, decide_eq_true_eq]
  all_goals
    have hO := hcO x
    dsimp only [Function.comp_apply, encBits_apply] at hO ⊢
    have hL := length_undelimit_le x
    have hY1 : 1 ≤ (J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hℓW : ℓ x.length ≤ (ℓ x.length + 1) ^ (dd + ed * 6 + 1) *
        ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)) :=
      (Nat.le_succ _).trans
        ((Nat.le_self_pow (by omega : dd + ed * 6 + 1 ≠ 0) _).trans
          (Nat.le_mul_of_pos_right _ hY1))
    set W := x.length + T x.length + (ℓ x.length + 1) ^ (dd + ed * 6 + 1) *
      ((J x.length + 1) * (Nat.log 2 (J x.length + 1) + 1)) with hW
    have e₁ : ((K + 1) * (cO + 1) + 2) * (W + 1) = cO * (K * (W + 1)) + K * (W + 1) +
        cO * (W + 1) + 3 * (W + 1) := by ring
    split_ifs with hs
    · have hT : _ ≤ K * (W + 1) := hbound x (of_decide_eq_true hs)
      have h₁ := Nat.mul_le_mul_left cO (Nat.add_le_add_right hT 1)
      have h₂ : cO ≤ cO * (W + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have e₂ : cO * (K * (W + 1) + 1) = cO * (K * (W + 1)) + cO := by ring
      omega
    · omega

/-- The problem of the diagonal below a cutoff is decidable within time
`O(n + T n + (ℓ n + 1) ^ k * (J n + 1) * (log (J n + 1) + 1))`, for an absolute constant `k`, when
the cutoff and the clock are computed within time and space `O(T n)`. -/
private theorem exists_setOf_cutDiagonal_mem_DTIME : ∃ k, ∀ {ℓ J T : ℕ → ℕ},
    ComputableInOWithOutput (fun x : List Bool => ℓ x.length) encBits encNat (fun x => T x.length)
      (fun x => T x.length) →
    ComputableInOWithOutput (fun x : List Bool => J x.length) encBits encNat (fun x => T x.length)
      (fun x => T x.length) →
    {x | cutDiagonal ℓ J x = true} ∈ DTIME encBits fun n =>
      n + T n + (ℓ n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) := by
  obtain ⟨k, hk⟩ := exists_computableInO_cutDiagonal
  exact ⟨k, fun hℓ hJ => setOf_mem_DTIME_of_computableInO (hk hℓ hJ) fun _ => le_rfl⟩

/-! ### The time hierarchy theorem -/

/-- **Time-class noninclusion from a clock and a cutoff.** If the cutoff tends to infinity, the
clock dominates every `c * f n + c` at infinitely many lengths, and `n + T n` plus the cost of the
universal run is eventually at most `g n`, then `DTIME g ⊄ DTIME f`. -/
private theorem exists_DTIME_not_subset_DTIME_of_cutoff : ∃ k, ∀ {f g ℓ J T : ℕ → ℕ},
    ComputableInOWithOutput (fun x : List Bool => ℓ x.length) encBits encNat (fun x => T x.length)
      (fun x => T x.length) →
    ComputableInOWithOutput (fun x : List Bool => J x.length) encBits encNat (fun x => T x.length)
      (fun x => T x.length) →
    (∀ L, ∀ᶠ n in atTop, L < ℓ n) → (∀ c, ∃ᶠ n in atTop, c * f n + c ≤ J n) →
    (∀ᶠ n in atTop, T n ≤ g n) →
    (∀ᶠ n in atTop,
      n + (ℓ n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) ≤ g n) →
    ¬DTIME encBits g ⊆ DTIME encBits f := by
  obtain ⟨k, hk⟩ := exists_setOf_cutDiagonal_mem_DTIME
  refine ⟨k, fun {f g ℓ J T} hℓ hJ hℓt hfJ hT hg h => ?_⟩
  refine setOf_cutDiagonal_notMem_DTIME hℓt hfJ (h ?_)
  have hev : ∀ᶠ n in atTop, n + T n + (ℓ n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) ≤
      2 * g n := by
    filter_upwards [hT, hg] with n h₁ h₂
    omega
  obtain ⟨C, hC⟩ := Nat.exists_le_mul_add_of_eventually_le hev
  refine DTIME_mono_of_le_mul_add (C := 2 * C) (fun n => (hC n).trans ?_) (hk hℓ hJ)
  rw [show 2 * C * g n = C * (2 * g n) by ring]
  omega

/-- **The time hierarchy theorem for a clock and a cutoff.** There is an absolute constant `k`
such that, if the cutoff `ℓ` tends to infinity, the clock `J` eventually exceeds every `c * f n + c`
and `ℓ` and `J` are computed within time and space `O(T n)` with `T n ≤ g n`, then `DTIME f` is
strictly contained in every `DTIME g` with
`n + (ℓ n + 1) ^ k * (J n + 1) * (log (J n + 1) + 1) ≤ g n` eventually
[Arora and Barak, Theorem 3.1][AroraBarak09]. The clock is priced separately, as part of `T`:
it need not be time-constructible. -/
theorem exists_DTIME_ssubset_DTIME_of_cutoff : ∃ k, ∀ {f g ℓ J T : ℕ → ℕ},
    ComputableInOWithOutput (fun x : List Bool => ℓ x.length) encBits encNat (fun x => T x.length)
      (fun x => T x.length) →
    ComputableInOWithOutput (fun x : List Bool => J x.length) encBits encNat (fun x => T x.length)
      (fun x => T x.length) →
    (∀ L, ∀ᶠ n in atTop, L < ℓ n) → (∀ c, ∀ᶠ n in atTop, c * f n + c ≤ J n) →
    (∀ᶠ n in atTop, T n ≤ g n) →
    (∀ᶠ n in atTop,
      n + (ℓ n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) ≤ g n) →
    DTIME encBits f ⊂ DTIME encBits g := by
  obtain ⟨k, hk⟩ := exists_DTIME_not_subset_DTIME_of_cutoff
  refine ⟨k, fun {f g ℓ J T} hℓ hJ hℓt hfJ hT hg => ⟨?_, hk hℓ hJ hℓt (fun c => (hfJ c).frequently)
    hT hg⟩⟩
  refine DTIME_mono_of_eventually_le ?_
  filter_upwards [hfJ 1, hg] with n h₁ h₂
  have : J n + 1 ≤ (ℓ n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1)) :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
  omega

end Cslib.Complexity

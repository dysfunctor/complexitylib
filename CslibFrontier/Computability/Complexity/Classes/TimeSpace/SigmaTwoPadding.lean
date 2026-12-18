/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Padding.Language
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Slowdown
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Polynomial padding and collapse contradiction for `Σ₂TIME`

Transfers a polynomial-time collapse `Σ₂TIME((n + 1) ^ b) ⊆ Σ₂TIME((n + 1) ^ a)` (`1 ≤ a`)
upward by any multiplier `k` with zero degree loss:
`Σ₂TIME((n + 1) ^ (b * k)) ⊆ Σ₂TIME((n + 1) ^ (a * k))`
(`Cslib.Complexity.SigmaTwoTIME_pow_mul_subset_of_subset`).

Unlike `Cslib.Complexity.NTIME_pow_mul_subset_of_subset`, `Σ₂TIME` accepts every certificate length
above its threshold, and linear-time binary length guards (`ComputableInPolyTime.natPair_inO`)
together with linear-time binary-to-unary padding (`ComputableInOWithOutput.natToUnary`) preserve
the degree
exactly for all `a ≥ 1` (with padding valid for all `b, k : ℕ` and unpadding at degree
`max (a * k) k` for all `a : ℕ` and `k ≥ 1`). Iterating this transfer collapses every polynomial
degree `Σ₂TIME((n + 1) ^ d)` down to a fixed degree; combined with a deterministic simulation
`NTIME(n) ⊆ DTIME(t)` and the slowdown lemma `SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow`, this
yields a contradiction with `NTIME_succ_pow_ssubset_NTIME_succ_pow`
(`Cslib.Complexity.SigmaTwoTIME_collapse_contradiction`) for any `B < A` with `2 ≤ A`, without
requiring a separate `Σ₂` time hierarchy theorem. Supports the time–space alternation-trading
program tracked in `#2896`.

## Main results

* `Cslib.Complexity.polynomialPadded_mem_SigmaTwoTIME`: padding into `Σ₂TIME`.
* `Cslib.Complexity.mem_SigmaTwoTIME_of_polynomialPadded_mem`: unpadding out of `Σ₂TIME`.
* `Cslib.Complexity.SigmaTwoTIME_pow_mul_subset_of_subset`: degree-preserving padding transfer.
* `Cslib.Complexity.SigmaTwoTIME_collapse_contradiction`: any strict polynomial `Σ₂TIME` collapse
  with `2 ≤ A` contradicts `NTIME(n) ⊆ DTIME(t)` for polynomially bounded `t`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **Padding into `Σ₂TIME`.** If `A ∈ Σ₂TIME((n + 1) ^ (b * k))`, then
`polynomialPadded A k ∈ Σ₂TIME((n + 1) ^ b)`. -/
theorem polynomialPadded_mem_SigmaTwoTIME {A : Set (List Bool)} {b k : ℕ}
    (hA : A ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ (b * k))) :
    polynomialPadded A k ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ b) := by
  obtain ⟨V, c, hV, hc⟩ := mem_SigmaTwoTIME_iff.mp hA
  let guard (x : List Bool) : Bool := decide (((undelimit x).length + 1) ^ k ≤ x.length)
  let V' (p : List Bool × (List Bool × List Bool)) : Bool :=
    if guard p.1 then V (undelimit p.1, p.2) else false
  have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide ((p.1 + 1) ^ k ≤ p.2))
      (encProd encNat encNat) encBool := by fun_prop
  have hguard :
    ComputableInOWithOutput guard encBits encBool (fun x => x.length) (fun x => x.length) := by
    have hlens :=
      (ComputableInOWithOutput.lengthNat.comp (ComputableInOWithOutput.undelimit' .id')).prod
      ComputableInOWithOutput.lengthNat
    refine (hle.natPair_inO.comp hlens).mono 5 (fun x => ?_) fun x => ?_
    all_goals
      have := length_undelimit_le x
      simp only [Function.comp_apply, encBits_apply]
      omega
  have hfst := ComputableInOWithOutput.fst encBits (encProd encBits encBits)
  have hsnd := ComputableInOWithOutput.snd encBits (encProd encBits encBits)
  have hV' : ComputableInOWithOutput V' (encCertTriple encBits) encBool
      (fun p => (encCertTriple encBits p).length) (fun p => (encCertTriple encBits p).length) := by
    have hraw :=
      (hguard.comp hfst).ite (hV.comp ((ComputableInOWithOutput.undelimit' hfst).prod hsnd))
      (ComputableInOWithOutput.const (encIn := encCertTriple encBits) (encMid := encBool) false)
    refine hraw.mono 8 (fun p => ?_) fun p => ?_
    all_goals
      have := length_undelimit_le p.1
      dsimp only [Function.comp_apply]
      split_ifs <;> enc_len [encCertTriple]
  refine mem_SigmaTwoTIME_iff.mpr ⟨V', c, hV', fun x L hL => ?_⟩
  rw [mem_polynomialPadded_iff]
  by_cases hg : ((undelimit x).length + 1) ^ k ≤ x.length
  · simp only [V', guard, hg, decide_true, ↓reduceIte, true_and]
    have hpow : ((undelimit x).length + 1) ^ (b * k) ≤ (x.length + 1) ^ b := by
      calc ((undelimit x).length + 1) ^ (b * k)
          = (((undelimit x).length + 1) ^ k) ^ b := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ (x.length + 1) ^ b := Nat.pow_le_pow_left (by omega) b
    have hL' : c * ((undelimit x).length + 1) ^ (b * k) + c ≤ L := by
      simp only [encBits_apply] at hL
      have := Nat.mul_le_mul_left c hpow
      omega
    exact hc (undelimit x) L (by simpa only [encBits_apply] using hL')
  · simp only [V', guard, hg, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, false_iff,
      not_exists, not_and]
    intro u _ h
    cases h (List.replicate L false) List.length_replicate

/-- **Unpadding out of `Σ₂TIME`.** If `polynomialPadded A k ∈ Σ₂TIME((n + 1) ^ a)` with `1 ≤ k`,
then `A ∈ Σ₂TIME((n + 1) ^ max (a * k) k)`. When `1 ≤ a`, `max (a * k) k = a * k`. -/
theorem mem_SigmaTwoTIME_of_polynomialPadded_mem {A : Set (List Bool)} {a k : ℕ} (hk : 1 ≤ k)
    (hB : polynomialPadded A k ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ a)) :
    A ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ max (a * k) k) := by
  obtain ⟨V, c, hV, hc⟩ := mem_SigmaTwoTIME_iff.mp hB
  let d : ℕ := max (a * k) k
  let pad (y : List Bool) : List Bool := delimit y ++ List.replicate ((y.length + 1) ^ k) true
  let V' (p : List Bool × (List Bool × List Bool)) : Bool := V (pad p.1, p.2)
  have hpad_ub (y : List Bool) : (pad y).length + 1 ≤ 3 * (y.length + 1) ^ k := by
    have h1 : y.length + 1 ≤ (y.length + 1) ^ k := Nat.le_self_pow (by omega) _
    have h2 : (pad y).length = 2 * y.length + 1 + (y.length + 1) ^ k := by
      simp only [pad, List.length_append, length_delimit, List.length_replicate]
    omega
  have hpow_pad (y : List Bool) :
      ((pad y).length + 1) ^ a ≤ 3 ^ a * (y.length + 1) ^ d := by
    calc ((pad y).length + 1) ^ a
        ≤ (3 * (y.length + 1) ^ k) ^ a := Nat.pow_le_pow_left (hpad_ub y) a
      _ = 3 ^ a * (y.length + 1) ^ (a * k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k a]
      _ ≤ 3 ^ a * (y.length + 1) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have hpad : ComputableInOWithOutput pad encBits encBits
      (fun y => (y.length + 1) ^ k) (fun y => (y.length + 1) ^ k) := by
    have hpow : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ k) encNat encNat :=
      ComputableInPolyTime.binary_pow' (by fun_prop) (.const k)
    have hrep :
      ComputableInOWithOutput (fun y : List Bool => List.replicate ((y.length + 1) ^ k) true)
        encBits encBits _ _ :=
      (ComputableInOWithOutput.natToUnary.comp
        (hpow.nat_inO.comp ComputableInOWithOutput.lengthNat)).of_enc_eq
        fun _ => rfl
    refine ((ComputableInOWithOutput.delimit' .id').bitsAppend' hrep).mono 6 (fun y => ?_) fun y =>
      ?_
    all_goals
      have h1 : y.length + 1 ≤ (y.length + 1) ^ k := Nat.le_self_pow (by omega) _
      simp only [Function.comp_apply, encBits_apply]
      omega
  have hfst := ComputableInOWithOutput.fst encBits (encProd encBits encBits)
  have hsnd := ComputableInOWithOutput.snd encBits (encProd encBits encBits)
  have hV' := hV.comp ((hpad.comp hfst).prod hsnd)
  let c' : ℕ := c * 3 ^ a + c + 3
  refine mem_SigmaTwoTIME_of_time_le (V := V') (c := c') (K := 64) hV'
    (fun y L hL u v hu hv => ?_) (fun y L hL => ?_)
  · have hpow_k : (y.length + 1) ^ k ≤ (y.length + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hpad_le_L : (pad y).length ≤ L :=
      ((Nat.le_succ _).trans (hpad_ub y)).trans
        (((Nat.mul_le_mul (by dsimp only [c']; omega) hpow_k).trans (Nat.le_add_right _ _)).trans
          hL)
    have hk_le_L : (y.length + 1) ^ k ≤ L :=
      hpow_k.trans (((Nat.le_mul_of_pos_left _ (by dsimp only [c']; omega)).trans
        (Nat.le_add_right _ _)).trans hL)
    have hL_le : L ≤ (encCertTriple encBits (y, u, v)).length := by
      enc_len [encCertTriple, hu, hv]
    have huv_le : (encProd encBits encBits (u, v)).length ≤
        (encCertTriple encBits (y, u, v)).length := by
      enc_len [encCertTriple]
    enc_len [Function.comp_apply, encCertTriple] at hL_le huv_le ⊢
  · have hL' : c * ((pad y).length + 1) ^ a + c ≤ L := by
      have h1 := Nat.mul_le_mul_left c (hpow_pad y)
      rw [← Nat.mul_assoc] at h1
      have h2 : c * 3 ^ a ≤ c' := by dsimp only [c']; omega
      have h3 : c ≤ c' := by dsimp only [c']; omega
      exact (Nat.add_le_add (h1.trans (Nat.mul_le_mul_right _ h2)) h3).trans hL
    exact (delimit_append_replicate_mem_polynomialPadded_iff le_rfl).symm.trans
      (hc (pad y) L (by simpa only [encBits_apply] using hL'))

/-- **Exact polynomial padding transfer for `Σ₂TIME`.** A collapse
`Σ₂TIME((n + 1) ^ b) ⊆ Σ₂TIME((n + 1) ^ a)` with `1 ≤ a` scales up by any multiplier `k`:
`Σ₂TIME((n + 1) ^ (b * k)) ⊆ Σ₂TIME((n + 1) ^ (a * k))`. -/
theorem SigmaTwoTIME_pow_mul_subset_of_subset {a b k : ℕ} (ha : 1 ≤ a)
    (h : SigmaTwoTIME encBits (fun n => (n + 1) ^ b) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ a)) :
    SigmaTwoTIME encBits (fun n => (n + 1) ^ (b * k)) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ (a * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact subset_rfl
  · intro A hA
    have hmax : max (a * k) k = a * k := max_eq_left (Nat.le_mul_of_pos_left k ha)
    simpa only [hmax] using
      mem_SigmaTwoTIME_of_polynomialPadded_mem hk (h (polynomialPadded_mem_SigmaTwoTIME hA))

/-- **Zero-hierarchy contradiction from a strict polynomial `Σ₂TIME` collapse.** If
`Σ₂TIME((n + 1) ^ A) ⊆ Σ₂TIME((n + 1) ^ B)` for `B < A` with `2 ≤ A` and `NTIME(n) ⊆ DTIME(t')`
with polynomially bounded `t'`, then `False` — derived directly from `SigmaTwoTIME` padding,
`SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow`, and `NTIME_succ_pow_ssubset_NTIME_succ_pow`. -/
theorem SigmaTwoTIME_collapse_contradiction {t' : ℕ → ℕ} {p q A B C : ℕ}
    (hN : NTIME encBits id ⊆ DTIME encBits t') (ht' : ∀ m, t' m ^ q ≤ C * (m + 1) ^ p)
    (hq : 0 < q) (hA : 2 ≤ A) (hBA : B < A)
    (hcol : SigmaTwoTIME encBits (fun n => (n + 1) ^ A) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ B)) :
    False := by
  let B' : ℕ := max B 1
  have hB' : 1 ≤ B' := le_max_right B 1
  have hBA' : B' < A := by dsimp only [B']; omega
  have hcol' : SigmaTwoTIME encBits (fun n => (n + 1) ^ A) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ B') :=
    hcol.trans (SigmaTwoTIME_mono fun n => Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left B 1))
  let D : ℕ := A * A
  have hcollapse : ∀ d : ℕ, SigmaTwoTIME encBits (fun n => (n + 1) ^ d) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ D) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd : d ≤ D
      · exact SigmaTwoTIME_mono fun n => Nat.pow_le_pow_right (Nat.succ_pos n) hd
      · set k := d / A + 1
        have hdk : d ≤ A * k := by
          have hdiv := Nat.div_add_mod d A
          have hmod := Nat.mod_lt d (by omega : 0 < A)
          dsimp only [k]
          nlinarith
        have hBk_lt : B' * k < d := by
          have hqA : A ≤ d / A := (Nat.le_div_iff_mul_le (by omega : 0 < A)).mpr
            (by dsimp only [D] at hd; omega)
          have hdiv := Nat.div_add_mod d A
          have hmul : (B' + 1) * (d / A + 1) ≤ A * (d / A + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add A, Nat.mul_one] at hmul
          dsimp only [k]
          omega
        exact (SigmaTwoTIME_mono fun n => Nat.pow_le_pow_right (Nat.succ_pos n) hdk).trans
          ((SigmaTwoTIME_pow_mul_subset_of_subset hB' hcol').trans (ih (B' * k) hBk_lt))
  let b_fin : ℕ := D * p + D + 1
  have hD_pos : 1 ≤ D := by dsimp only [D]; nlinarith
  have hDb : D ≤ b_fin := by dsimp only [b_fin]; omega
  have hDpq : D * p ≤ b_fin * q :=
    (show D * p ≤ b_fin by dsimp only [b_fin]; omega).trans (Nat.le_mul_of_pos_right _ hq)
  have hS2_N : SigmaTwoTIME encBits (fun n => (n + 1) ^ D) ⊆
      NTIME encBits (fun n => (n + 1) ^ b_fin) :=
    SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow hN ht' hq hD_pos hDb hDpq
  have hN_sub : NTIME encBits (fun n => (n + 1) ^ (b_fin + 1)) ⊆
      NTIME encBits (fun n => (n + 1) ^ b_fin) :=
    NTIME_subset_SigmaTwoTIME.trans ((hcollapse (b_fin + 1)).trans hS2_N)
  exact (NTIME_succ_pow_ssubset_NTIME_succ_pow (by dsimp only [b_fin]; omega)
    (Nat.lt_succ_self b_fin)).not_subset hN_sub

end Cslib.Complexity

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime

import CslibFrontier.Computability.Complexity.Classes.Constructible.Log
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LogClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time `i.o.` separation with `n + c log n` advice

Derives the unconditional polynomial-time corollary of the Vyas–Williams `i.o.` time hierarchy
theorem (`Cslib.Complexity.exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice`,
[Vyas and Williams][VyasWilliams2023], Theorem 1, unrelativized `A = ∅` case): for all `d ≥ 1`
and `c : ℕ`, `DTIME encBits (fun n => (n + 1) ^ (d + c + 1))` is not contained in
`InfinitelyOften encBits` of
`DTIMEWithAdvice (fun n => (n + 1) ^ d) (fun n => n + c * Nat.log 2 (n + 2))`.

## Main results

* `Cslib.Complexity.DTIME_poly_not_subset_infinitelyOften_DTIMEWithAdvice_log`: polynomial-time
  `i.o.` separation against `n + c log n` advice.

## References

* [N. Vyas, R. R. Williams, *On Oracles and Algorithmic Methods for Proving Lower Bounds*,
  ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26][VyasWilliams2023]
-/

public section

namespace Cslib.Complexity

open Filter _root_.Turing.MultiTapeTM Cslib.Complexity.MissingString

/-! ### Unconditional polynomial-time corollary against `n + c log n` advice -/

private theorem eventually_log_pow_le_succ (C K : ℕ) :
    ∀ᶠ n in atTop, C * (Nat.log 2 (n + 4) + 5) ^ K ≤ n + 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun m => C * (m + 5) ^ K + 4) (by fun_prop))
  filter_upwards [eventually_ge_atTop (2 ^ N)] with n hn
  have hlog : N ≤ Nat.log 2 (n + 4) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (hn.trans (by omega))
  have hlt := hN (Nat.log 2 (n + 4)) hlog
  have hpow : 2 ^ Nat.log 2 (n + 4) ≤ n + 4 := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem computableInO_log_add_const (m : ℕ) :
    ComputableInOWithOutput (fun x : List Bool => Nat.log 2 (x.length + m)) encBits encUnary
      (fun x => x.length) (fun x => x.length) := by
  have hadd : ComputableInPolyTime (fun n : ℕ => n + m) encNat encNat :=
    ComputableInPolyTime.binary_add' (by fun_prop) (ComputableInPolyTime.const m)
  obtain ⟨d, _, hdeg⟩ := (ComputableInPolyTime.binary_log_two.comp hadd).exists_degree
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le d
  refine (hdeg.inO.comp ComputableInOWithOutput.lengthNat).mono (C + 4) (fun x => ?_) fun x => ?_
  all_goals
    have h1 := hC x.length
    clear * - h1; nlinarith

private theorem computableInO_mul_log_add_const (c m : ℕ) :
    ComputableInOWithOutput (fun x : List Bool => c * Nat.log 2 (x.length + m)) encBits encUnary
      (fun x => x.length) (fun x => x.length) := by
  induction c with
  | zero =>
    have h0 : ComputableInOWithOutput (fun _ : List Bool => (0 : ℕ)) encBits encUnary
        (fun x => (encBits x).length) (fun x => (encBits x).length) :=
          ComputableInOWithOutput.const 0
    exact (h0.of_enc_eq (encC := encUnary) (g := fun x => 0 * Nat.log 2 (x.length + m))
      fun _ => by simp only [Nat.zero_mul]).mono 1
      (T' := fun x => x.length) (S' := fun x => x.length)
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  | succ c ih =>
    have hadd := ((ComputableInDegree.fst encUnary encUnary).unaryAdd
      (ComputableInDegree.snd encUnary encUnary) le_rfl le_rfl).inO_one
    have h1 := hadd.comp (ih.prod (computableInO_log_add_const m))
    refine (h1.of_enc_eq (g := fun x => (c + 1) * Nat.log 2 (x.length + m))
      fun x => by simp only [Function.comp_apply, Nat.succ_mul]).mono (2 * (c + 2) * (m + 1) + 16)
      (fun x => ?_) fun x => ?_
    all_goals
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      have hlog : Nat.log 2 (x.length + m) ≤ x.length + m := Nat.log_le_self 2 _
      have hmul : c * Nat.log 2 (x.length + m) ≤ c * (x.length + m) := Nat.mul_le_mul_left c hlog
      have hxm : x.length + m ≤ (m + 1) * (x.length + 1) := by nlinarith
      have hcm : (c + 1) * (x.length + m) ≤ (c + 1) * (m + 1) * (x.length + 1) :=
        (Nat.mul_le_mul_left (c + 1) hxm).trans_eq (by ring)
      clear * - hlog hmul hcm; nlinarith

private theorem computableInO_log_log_add_four :
    ComputableInOWithOutput
      (fun x : List Bool => Nat.log 2 (Nat.log 2 (x.length + 4) + 2)) encBits encUnary
      (fun x => x.length) (fun x => x.length) := by
  have hadd := ((ComputableInDegree.fst encUnary encUnary).unaryAdd
    (ComputableInDegree.snd encUnary encUnary) le_rfl le_rfl).inO_one
  have hinner :
    ComputableInOWithOutput (fun x : List Bool => Nat.log 2 (x.length + 4) + 2) encBits encUnary
      (fun x => x.length) (fun x => x.length) :=
    (hadd.comp ((computableInO_log_add_const 4).prod (ComputableInOWithOutput.const 2))).mono 16
      (fun x => by
        simp only [length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
        have := Nat.log_le_self 2 (x.length + 4); omega)
      (fun x => by
        simp only [length_encProd, encUnary_apply, encBits_apply, List.length_replicate]
        have := Nat.log_le_self 2 (x.length + 4); omega)
  obtain ⟨dl, _, hdeg⟩ := ComputableInPolyTime.unary_log_two.exists_degree
  obtain ⟨C, hC⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun m => (m + 3) ^ dl) (by fun_prop)
  refine (hdeg.inO.comp hinner).mono (5 * C + 8) (fun x => ?_) fun x => ?_
  all_goals
    simp only [encUnary_apply, List.length_replicate]
    have h1 : (Nat.log 2 (x.length + 4) + 2 + 1) ^ dl ≤ C * 2 ^ Nat.log 2 (x.length + 4) := by
      simpa only [show Nat.log 2 (x.length + 4) + 2 + 1 = Nat.log 2 (x.length + 4) + 3 by omega]
        using hC (Nat.log 2 (x.length + 4))
    have h2 : 2 ^ Nat.log 2 (x.length + 4) ≤ x.length + 4 := Nat.pow_log_le_self 2 (by omega)
    have h3 : C * 2 ^ Nat.log 2 (x.length + 4) ≤ 5 * C * (x.length + 1) := by
      calc _ ≤ C * (x.length + 4) := Nat.mul_le_mul_left C h2
        _ ≤ C * (5 * (x.length + 1)) := Nat.mul_le_mul_left C (by omega)
        _ = 5 * C * (x.length + 1) := by ring
    clear * - h1 h3; nlinarith

private theorem poly_clock_nlogn_bound {d n : ℕ} (hd : 1 ≤ d) :
    let t := (n + 1) ^ d
    let J := t * (Nat.size t + 1)
    let L := Nat.log 2 (n + 4) + 5
    (J + 1) * (Nat.log 2 (J + 1) + 1) ≤ (4 * d + 8) ^ 2 * L ^ 2 * t := by
  dsimp only
  set t := (n + 1) ^ d
  set J := t * (Nat.size t + 1)
  set L := Nat.log 2 (n + 4) + 5
  have hL5 : 5 ≤ L := by omega
  have htn_pos : 1 ≤ t := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have htsize : Nat.size t ≤ d * L := by
    rw [Nat.size_le]
    have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 4) + 1) :=
      (by omega : n + 1 < n + 4).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 4))
    have hexp : (Nat.log 2 (n + 4) + 1) * d ≤ d * L := by
      rw [mul_comm]; exact Nat.mul_le_mul_left d (by dsimp only [L]; omega)
    calc t = (n + 1) ^ d := rfl
      _ < (2 ^ (Nat.log 2 (n + 4) + 1)) ^ d := Nat.pow_lt_pow_left hlt (by omega)
      _ = 2 ^ ((Nat.log 2 (n + 4) + 1) * d) := (pow_mul 2 _ d).symm
      _ ≤ 2 ^ (d * L) := Nat.pow_le_pow_right (by decide) hexp
  have hJ_le : J + 1 ≤ (d + 2) * L * t := by
    have h1 : t * (Nat.size t + 1) + 1 ≤ t * (d * L + 2) := by
      have hmul := Nat.mul_le_mul_left t (Nat.add_le_add_right htsize 1)
      have hdist : t * (d * L + 2) = t * (d * L + 1) + t := by ring
      omega
    calc J + 1 ≤ t * (d * L + 2) := h1
      _ ≤ t * ((d + 2) * L) := Nat.mul_le_mul_left _ (by
          have hEq : (d + 2) * L = d * L + 2 * L := by ring
          omega)
      _ = (d + 2) * L * t := by ring
  have hlogJ : Nat.log 2 (J + 1) + 1 ≤ (2 * d + 4) * L := by
    have h1 : J + 1 < 2 ^ ((2 * d + 3) * L) := by
      have hlt1 : n + 1 < 2 ^ L :=
        (by omega : n + 1 < n + 4).trans
          ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 4)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
      have hlt2 : t < 2 ^ (d * L) := by
        calc t = (n + 1) ^ d := rfl
          _ < (2 ^ L) ^ d := Nat.pow_lt_pow_left hlt1 (by omega)
          _ = 2 ^ (d * L) := by rw [← pow_mul, mul_comm]
      have hlt3 : (d + 2) * L ≤ 2 ^ ((d + 3) * L) := by
        have hmul : (d + 2) * L ≤ 2 ^ (d + 2) * 2 ^ L :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
        rw [← pow_add] at hmul
        exact hmul.trans (Nat.pow_le_pow_right (by decide) (by clear * - hL5; nlinarith))
      calc J + 1 ≤ (d + 2) * L * t := hJ_le
        _ < 2 ^ ((d + 3) * L) * 2 ^ (d * L) :=
          Nat.mul_lt_mul_of_le_of_lt hlt3 hlt2 (Nat.two_pow_pos _)
        _ = 2 ^ ((2 * d + 3) * L) := by rw [← pow_add]; congr 1; ring
    have hlt_log := Nat.log_lt_of_lt_pow (by omega) h1
    have hstep : (2 * d + 3) * L + 1 ≤ (2 * d + 4) * L := by
      have hEq : (2 * d + 4) * L = (2 * d + 3) * L + L := by ring
      omega
    omega
  have hcoef : (d + 2) * (2 * d + 4) ≤ (4 * d + 8) ^ 2 := by clear * -; nlinarith
  calc _ ≤ ((d + 2) * L * t) * ((2 * d + 4) * L) := Nat.mul_le_mul hJ_le hlogJ
    _ = ((d + 2) * (2 * d + 4)) * (L ^ 2 * t) := by ring
    _ ≤ (4 * d + 8) ^ 2 * (L ^ 2 * t) := Nat.mul_le_mul_right _ hcoef
    _ = (4 * d + 8) ^ 2 * L ^ 2 * t := by ring

private theorem eventually_poly_dom_adviceTimeDiagonal (d c k : ℕ) (hd : 1 ≤ d) :
    let t : ℕ → ℕ := fun n => (n + 1) ^ d
    let J : ℕ → ℕ := fun n => t n * (Nat.size (t n) + 1)
    let α : ℕ → ℕ := fun n => c * Nat.log 2 (n + 2)
    let β : ℕ → ℕ := fun n => Nat.log 2 (Nat.log 2 (n + 4) + 2)
    ∀ᶠ n in atTop, (α n + β n + 2) * 2 ^ (α n + β n) *
      (n + (α n + β n + 2) ^ k +
        (β n + 1) ^ k * ((J n + 1) * (Nat.log 2 (J n + 1) + 1))) ≤ (n + 1) ^ (d + c + 1) := by
  dsimp only
  let C0 : ℕ := 16 * 2 ^ c * (c + 2) ^ (k + 1) * (4 * d + 8) ^ 2
  filter_upwards [eventually_log_pow_le_succ C0 (k + 6), eventually_ge_atTop 4] with n hbig h4
  set tn := (n + 1) ^ d
  set Jn := tn * (Nat.size tn + 1)
  set an := c * Nat.log 2 (n + 2)
  set bn := Nat.log 2 (Nat.log 2 (n + 4) + 2)
  set L := Nat.log 2 (n + 4) + 5
  have hα_le : an ≤ c * L :=
    Nat.mul_le_mul_left c ((Nat.log_mono_right (by omega : n + 2 ≤ n + 4)).trans (by omega))
  have hβ_le : bn ≤ L := (Nat.log_le_self 2 _).trans (by omega)
  have hu_le : an + bn + 2 ≤ (c + 2) * L := by
    have : (c + 2) * L = c * L + 2 * L := by ring
    omega
  have h2α : 2 ^ an ≤ 2 ^ c * (n + 1) ^ c := by
    dsimp only [an]; rw [mul_comm c, pow_mul]
    have hbase : 2 ^ Nat.log 2 (n + 2) ≤ 2 * (n + 1) :=
      (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
    exact (Nat.pow_le_pow_left hbase c).trans_eq (mul_pow 2 (n + 1) c)
  have h2β : 2 ^ bn ≤ L := by
    dsimp only [bn]
    have := Nat.pow_log_le_self 2 (by omega : Nat.log 2 (n + 4) + 2 ≠ 0); omega
  have houter : (an + bn + 2) * 2 ^ (an + bn) ≤ 2 ^ c * (c + 2) * L ^ 2 * (n + 1) ^ c := by
    have h2ab : 2 ^ (an + bn) ≤ 2 ^ c * (n + 1) ^ c * L := by
      rw [pow_add]; exact Nat.mul_le_mul h2α h2β
    calc _ ≤ ((c + 2) * L) * (2 ^ c * (n + 1) ^ c * L) := Nat.mul_le_mul hu_le h2ab
      _ = 2 ^ c * (c + 2) * L ^ 2 * (n + 1) ^ c := by ring
  set M := (c + 2) ^ k * (4 * d + 8) ^ 2 * L ^ (k + 3) * tn
  have h4d8 : 1 ≤ (4 * d + 8) ^ 2 := Nat.one_le_pow 2 (4 * d + 8) (by omega)
  have htn_pos : 1 ≤ tn := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have hterm1 : n ≤ M := ((Nat.le_succ n).trans (Nat.le_self_pow (by omega : d ≠ 0) (n + 1))).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos
      (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) h4d8) (Nat.one_le_pow _ _ (by omega))))
  have hterm2 : (an + bn + 2) ^ k ≤ M := by
    have hu_pow : (an + bn + 2) ^ k ≤ (c + 2) ^ k * L ^ k :=
      (Nat.pow_le_pow_left hu_le k).trans_eq (mul_pow (c + 2) L k)
    calc (an + bn + 2) ^ k ≤ (c + 2) ^ k * L ^ (k + 3) :=
          hu_pow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ ((c + 2) ^ k * L ^ (k + 3)) * ((4 * d + 8) ^ 2 * tn) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos h4d8 htn_pos)
      _ = M := by dsimp only [M]; ring
  have hterm3 : (bn + 1) ^ k * ((Jn + 1) * (Nat.log 2 (Jn + 1) + 1)) ≤ M := by
    have hβ_pow : (bn + 1) ^ k ≤ (c + 2) ^ k * L ^ k :=
      ((Nat.pow_le_pow_left (by omega : bn + 1 ≤ 2 * L) k).trans_eq (mul_pow 2 L k)).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k))
    have hLk2 : L ^ k * L ^ 2 ≤ L ^ (k + 3) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc _ ≤ ((c + 2) ^ k * L ^ k) * ((4 * d + 8) ^ 2 * L ^ 2 * tn) :=
          Nat.mul_le_mul hβ_pow (poly_clock_nlogn_bound hd)
      _ = (c + 2) ^ k * (4 * d + 8) ^ 2 * (L ^ k * L ^ 2) * tn := by ring
      _ ≤ M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLk2)
  have hinner : n + (an + bn + 2) ^ k +
      (bn + 1) ^ k * ((Jn + 1) * (Nat.log 2 (Jn + 1) + 1)) ≤
      4 * (c + 2) ^ k * (4 * d + 8) ^ 2 * L ^ (k + 3) * tn := by
    have h4M : 4 * M = 4 * (c + 2) ^ k * (4 * d + 8) ^ 2 * L ^ (k + 3) * tn := by
      dsimp only [M]; ring
    omega
  have hLpow : L ^ 2 * L ^ (k + 3) ≤ L ^ (k + 6) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  calc (an + bn + 2) * 2 ^ (an + bn) *
        (n + (an + bn + 2) ^ k +
          (bn + 1) ^ k * ((Jn + 1) * (Nat.log 2 (Jn + 1) + 1)))
      ≤ (2 ^ c * (c + 2) * L ^ 2 * (n + 1) ^ c) *
          (4 * (c + 2) ^ k * (4 * d + 8) ^ 2 * L ^ (k + 3) * tn) :=
        Nat.mul_le_mul houter hinner
    _ = (4 * 2 ^ c * (c + 2) ^ (k + 1) * (4 * d + 8) ^ 2 * (L ^ 2 * L ^ (k + 3))) *
          ((n + 1) ^ c * (n + 1) ^ d) := by dsimp only [tn]; rw [pow_succ]; ring
    _ ≤ (C0 * L ^ (k + 6)) * ((n + 1) ^ c * (n + 1) ^ d) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ hLpow)
        dsimp only [C0]
        have h416 : 4 * (2 ^ c * (c + 2) ^ (k + 1) * (4 * d + 8) ^ 2) ≤
            16 * (2 ^ c * (c + 2) ^ (k + 1) * (4 * d + 8) ^ 2) := by omega
        calc 4 * 2 ^ c * (c + 2) ^ (k + 1) * (4 * d + 8) ^ 2
            = 4 * (2 ^ c * (c + 2) ^ (k + 1) * (4 * d + 8) ^ 2) := by ring
          _ ≤ 16 * (2 ^ c * (c + 2) ^ (k + 1) * (4 * d + 8) ^ 2) := h416
          _ = 16 * 2 ^ c * (c + 2) ^ (k + 1) * (4 * d + 8) ^ 2 := by ring
    _ ≤ (n + 1) * ((n + 1) ^ c * (n + 1) ^ d) := Nat.mul_le_mul_right _ hbig
    _ = (n + 1) ^ (d + c + 1) := by rw [pow_succ, pow_add]; ring

/-- **Unconditional polynomial-time `i.o.` separation with `n + c log n` advice**
(corollary of [Vyas and Williams][VyasWilliams2023], Theorem 1):
for every degree `d ≥ 1` and every `c : ℕ`, uniform `DTIME[(n + 1)^(d + c + 1)]` (with zero
advice) is not contained in `i.o.-DTIME[(n + 1)^d] / (n + c * ⌊log₂(n + 2)⌋)`. -/
theorem DTIME_poly_not_subset_infinitelyOften_DTIMEWithAdvice_log (d c : ℕ) (hd : 1 ≤ d) :
    ¬ DTIME encBits (fun n => (n + 1) ^ (d + c + 1)) ⊆
      InfinitelyOften encBits
        (DTIMEWithAdvice (fun n => (n + 1) ^ d) (fun n => n + c * Nat.log 2 (n + 2))) := by
  obtain ⟨k, hk⟩ := exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice
  let t : ℕ → ℕ := fun n => (n + 1) ^ d
  let J : ℕ → ℕ := fun n => t n * (Nat.size (t n) + 1)
  let α : ℕ → ℕ := fun n => c * Nat.log 2 (n + 2)
  let β : ℕ → ℕ := fun n => Nat.log 2 (Nat.log 2 (n + 4) + 2)
  have hJ_tc : TimeConstructible J := (timeConstructible_succ_pow d).mul_size_succ
  have hα_inO : ComputableInOWithOutput (fun x : List Bool => α x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length) :=
    (computableInO_mul_log_add_const c 2).mono 1 (fun _ => by omega) (fun _ => by omega)
  have hβ_inO : ComputableInOWithOutput (fun x : List Bool => β x.length) encBits encUnary
      (fun x => x.length + α x.length + β x.length)
      (fun x => x.length + α x.length + β x.length) :=
    computableInO_log_log_add_four.mono 1 (fun _ => by omega) (fun _ => by omega)
  have hβ_top : Tendsto β atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨2 ^ (2 ^ M), fun n hn => ?_⟩
    have h1 : 2 ^ M ≤ Nat.log 2 (n + 4) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (hn.trans (by omega))
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (h1.trans (by omega))
  have hblock : ∀ᶠ n in atTop, dyadicBlockExp (α n) (β n) ≤ n := by
    filter_upwards [eventually_log_pow_le_succ (c + 4) 1, eventually_ge_atTop 10] with n hn h10
    have hα_le : α n ≤ c * Nat.log 2 (n + 4) :=
      Nat.mul_le_mul_left c (Nat.log_mono_right (by omega))
    have hβ_le : β n ≤ Nat.log 2 (n + 4) + 2 := Nat.log_le_self 2 _
    unfold dyadicBlockExp
    have hlog : Nat.log 2 (α n + β n + 2) ≤ α n + β n + 2 := Nat.log_le_self 2 _
    have hn1 : (c + 4) * (Nat.log 2 (n + 4) + 5) ≤ n + 1 := by simpa only [pow_one] using hn
    clear * - hα_le hβ_le hlog hn1 h10; nlinarith
  have htJ : ∀ c₁ c₂, ∀ᶠ n in atTop, c₁ * t n + c₂ ≤ J n := by
    intro c₁ c₂
    have hlin : ∀ n, n ≤ t n := fun n =>
      (Nat.le_succ n).trans (Nat.le_self_pow (by omega : d ≠ 0) (n + 1))
    filter_upwards [eventually_mul_add_le_mul_size_succ hlin (max c₁ c₂)] with n hn
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (le_max_right _ _)).trans hn
  exact hk hJ_tc hα_inO hβ_inO hβ_top hblock htJ
    (eventually_poly_dom_adviceTimeDiagonal d c k hd)

end Cslib.Complexity

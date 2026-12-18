/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Tabulating a polynomial-time callback in quasi-linear time

`ComputableInO.tabulate`: for an emitter `emit : P × ℕ → List Bool` computable in polynomial
time, the word `emit (p, lo) ++ emit (p, lo + 1) ++ ⋯ ++ emit (p, lo + k - 1) ++ finish` is
computable within time `(k + 1) · Y ^ D` and workspace `Y ^ D`, where `Y = |p| + log (lo + k) + 1`
and `D` depends only on `emit`. The count `k` is given in unary; each block is written to the output
once and never copied, so the cost is quasi-linear in the number of blocks when `|p|` and
`log lo` are polylogarithmic. The workspace grows only polylogarithmically in `lo + k` (as
`(|p| + log (lo + k) + 1) ^ D`), not linearly with `k` or with the output length.

## Main results

* `Turing.MultiTapeTM.ComputableInO.tabulate`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib

variable {P : Type} {encP : P ↪ List Bool}

namespace Tabulate

/-- `k` steps of the counter `(p, i) ↦ (p, i + 1)` add `k` to the counter. -/
private theorem iterate_succ_snd {σ : Type*} (s : σ × ℕ) (k : ℕ) :
    (fun s : σ × ℕ => (s.1, s.2 + 1))^[k] s = (s.1, s.2 + k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [Prod.mk.injEq, true_and]
    omega

private theorem length_encProd_le (p : P) {m n : ℕ} (h : m ≤ n) :
    (encProd encP encNat (p, m)).length ≤ 2 * ((encP p).length + Nat.size n + 1) := by
  have e : (encNat m).length = Nat.size m := Nat.size_eq_bits_len m
  have := Nat.size_le_size h
  rw [length_encProd, e]
  dsimp only
  omega

/-- A polynomial in the length of a visited state is bounded by `3 ^ d · Y ^ D`. -/
private theorem pow_le (p : P) {m n Y d D : ℕ} (h : m ≤ n)
    (hY : (encP p).length + Nat.size n + 1 ≤ Y) (hd : d ≤ D) :
    ((encProd encP encNat (p, m)).length + 1) ^ d ≤ 3 ^ d * Y ^ D := by
  have e := length_encProd_le (encP := encP) p h
  have hY1 : 1 ≤ Y := by omega
  calc ((encProd encP encNat (p, m)).length + 1) ^ d ≤ (3 * Y) ^ d :=
        Nat.pow_le_pow_left (by omega) d
    _ = 3 ^ d * Y ^ d := Nat.mul_pow _ _ _
    _ ≤ 3 ^ d * Y ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 hd)

/-- The time arithmetic of `ComputableInO.tabulate`. -/
private theorem key (a M k Y Z t : ℕ) (hYZ : Y ≤ Z) (ht : t ≤ k * (M * Z)) :
    a + t + 2 * Y + 1 ≤ (a + M + 10) * ((k + 1) * Z + 1) := by
  nlinarith [Nat.zero_le (a * ((k + 1) * Z)), Nat.zero_le (M * Z)]

/-- The space arithmetic of `ComputableInO.tabulate`. -/
private theorem space_le (M Y Z : ℕ) (hYZ : Y ≤ Z) : M * Z + 2 * Y + 1 ≤ (M + 3) * (Z + 1) := by
  nlinarith

end Tabulate

open Tabulate in
/-- **Tabulating a polynomial-time emitter.** If `emit : P × ℕ → List Bool` is computable in
polynomial time, then `(p, lo, k) ↦ emit (p, lo) ++ ⋯ ++ emit (p, lo + k - 1) ++ finish` is
computable within time `(k + 1) · Y ^ D` and workspace `Y ^ D`, with
`Y = |p| + log (lo + k) + 1`, for some `D` depending only on `emit`. The count `k` is read in
unary; each block is written once to the output and never copied, so the workspace grows only
polylogarithmically in `lo + k` (as `(|p| + log (lo + k) + 1) ^ D`), not linearly with `k` or with
the output length. -/
theorem ComputableInO.tabulate {emit : P × ℕ → List Bool}
    (hemit : ComputableInPolyTime emit (encProd encP encNat) encBits) (finish : List Bool) :
    ∃ D, ComputableInO
      (fun q : (P × ℕ) × ℕ =>
        (List.range q.2).flatMap (fun r => emit (q.1.1, q.1.2 + r)) ++ finish)
      (encProd (encProd encP encNat) encUnary) encBits
      (fun q => (q.2 + 1) * ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D)
      (fun q => ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D) := by
  obtain ⟨dN, _, hN⟩ := (show ComputableInPolyTime (fun s : P × ℕ => (s.1, s.2 + 1))
    (encProd encP encNat) (encProd encP encNat) by fun_prop).exists_degree
  obtain ⟨tN, sN, ⟨cN, htN⟩, ⟨cN', hsN⟩, hN⟩ := hN.1
  obtain ⟨dE, _, hE⟩ := hemit.exists_degree
  obtain ⟨tE, sE, ⟨cE, htE⟩, ⟨cE', hsE⟩, hE⟩ := hE.1
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (α := P × ℕ)
    (encIn := encProd encP encNat) (encOut := encBits) finish
  let Y : (P × ℕ) × ℕ → ℕ := fun x => (encP x.1.1).length + Nat.size (x.1.2 + x.2) + 1
  let D := dN + dE + 1
  let M := cN * 3 ^ dN + cE * 3 ^ dE + cN' * 3 ^ dN + cE' * 3 ^ dE + 5
  have hY1 (x : (P × ℕ) × ℕ) : 1 ≤ Y x := by simp only [Y]; omega
  have hYD (x : (P × ℕ) × ℕ) : Y x ≤ Y x ^ D := Nat.le_self_pow (by omega) _
  have hst (x : (P × ℕ) × ℕ) (i : ℕ) (hi : i ≤ x.2) :
      (encProd encP encNat ((fun s : P × ℕ => (s.1, s.2 + 1))^[i] x.1)).length ≤ 2 * Y x := by
    rw [iterate_succ_snd]; exact length_encProd_le _ (by omega)
  have hpw (x : (P × ℕ) × ℕ) (i : ℕ) (hi : i ≤ x.2) (d : ℕ) (hd : d ≤ D) :
      ((encProd encP encNat ((fun s : P × ℕ => (s.1, s.2 + 1))^[i] x.1)).length + 1) ^ d ≤
        3 ^ d * Y x ^ D := by
    rw [iterate_succ_snd]; exact pow_le _ (by omega) le_rfl hd
  have hM (x : (P × ℕ) × ℕ) : M * Y x ^ D = cN * (3 ^ dN * Y x ^ D) + cE * (3 ^ dE * Y x ^ D) +
      cN' * (3 ^ dN * Y x ^ D) + cE' * (3 ^ dE * Y x ^ D) + 5 * Y x ^ D := by
    simp only [M]; ring
  obtain ⟨k, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hN hE hF
    (R := fun x _ => M * Y x ^ D) (Q := fun x => M * Y x ^ D) (B := fun x => 2 * Y x)
    (fun x i hi => by
      have h₁ := (htN _).trans (Nat.mul_le_mul_left cN (hpw x i hi.le dN (by omega)))
      have h₂ := (htE _).trans (Nat.mul_le_mul_left cE (hpw x i hi.le dE (by omega)))
      have h₃ := hst x i hi.le
      have h₄ := hst x (i + 1) hi
      have := hM x
      have := hYD x
      have := hY1 x
      omega)
    (fun x i hi => by
      have h₁ := (hsN _).trans (Nat.mul_le_mul_left cN' (hpw x i hi.le dN (by omega)))
      have h₂ := (hsE _).trans (Nat.mul_le_mul_left cE' (hpw x i hi.le dE (by omega)))
      have := hM x
      omega)
    (fun x i hi => hst x i hi)
  have he (x : (P × ℕ) × ℕ) :
      ((List.range x.2).map fun i => emit ((fun s : P × ℕ => (s.1, s.2 + 1))^[i] x.1)).flatten ++
      Function.const (P × ℕ) finish ((fun s : P × ℕ => (s.1, s.2 + 1))^[x.2] x.1) =
      (List.range x.2).flatMap (fun r => emit (x.1.1, x.1.2 + r)) ++ finish := by
    simp [iterate_succ_snd, List.flatMap_def]
  simp only [he] at h
  refine ⟨D, ComputableInO.of_bounds h ⟨k * (cF + M + 10), fun x => ?_⟩
    ⟨k * (M + 3), fun x => ?_⟩⟩
  · rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (key _ _ _ _ _ _ (hYD x) ?_)
    simp [Y]
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by simpa using space_le M (Y x) (Y x ^ D) (hYD x))

end Turing.MultiTapeTM

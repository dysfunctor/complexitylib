/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimeCutoff
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Exponential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared certificate, budget, windowed universal simulation, and universal `NTIME (2 ^ n)` language

This module collects the certificate-length and step-budget parameters
(`Cslib.Complexity.FineExpLazyDiagonal.certLen`, `Cslib.Complexity.FineExpLazyDiagonal.budget`),
their `O(t log t)` windowed universal-simulation certificates and arithmetic bounds, and the
resulting universal `NTIME (2 ^ n)` language (`Cslib.Complexity.FineExpLazyDiagonal.univLang`)
with `O(log |x|)`-padded embeddings (`Cslib.Complexity.FineExpLazyDiagonal.embed`).

It serves both the fine nondeterministic exponential time hierarchy
(`CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime`)
and the circuit-output Williams Fact 3.1 reduction
(`CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.CircuitFact31`).

## Main definitions

* `Cslib.Complexity.FineExpLazyDiagonal.certLen`: certificate length
  `2 ^ (m - e * Nat.size (m + 1))`, an exact power of two constructible in unary in `O(2 ^ m)` time.
* `Cslib.Complexity.FineExpLazyDiagonal.budget`: step budget
  `(2 * |y| + 2 + certLen e |y|) * (Nat.size (|y| + 1) + 1)`.
* `Cslib.Complexity.FineExpLazyDiagonal.encWindowedInput`: encoding of four-tuples
  `((code, clockSrc), (word, cert))` for the windowed universal simulator.
* `Cslib.Complexity.FineExpLazyDiagonal.univLang`, `Cslib.Complexity.FineExpLazyDiagonal.embed`:
  the universal `NTIME (2 ^ n)` language and its `O(log |x|)`-padded embedding.

## Main results

* `Cslib.Complexity.FineExpLazyDiagonal.computableInPolyTime_certExp`,
  `Cslib.Complexity.FineExpLazyDiagonal.computableInPolyTime_budgetOfY`: polynomial-time
  construction of the certificate exponent (unary) and step budget (binary).
* `Cslib.Complexity.FineExpLazyDiagonal.exists_computableInO_certLen`: unary construction of
  `certLen e (|x| + shift)` in `O(2 ^ |x|)` time and space.
* `Cslib.Complexity.FineExpLazyDiagonal.exists_computableInO_windowedLazyAccepts`: `O(t log t)`
  windowed universal simulation on `((code, clockSrc), (word, cert))`.
* `Cslib.Complexity.FineExpLazyDiagonal.windowedSim_mainTerm_le`: arithmetic bound on the dominant
  simulation term at input length `|y|`.
* `Cslib.Complexity.FineExpLazyDiagonal.exists_univLang_mem_NTIME`,
  `Cslib.Complexity.FineExpLazyDiagonal.exists_embed_of_mem_NTIME`,
  `Cslib.Complexity.FineExpLazyDiagonal.computableInPolyTime_embed`,
  `Cslib.Complexity.FineExpLazyDiagonal.embed_width_bounds`: membership, universality, polynomial
  computability, and logarithmic length bounds for `univLang` and `embed`.
-/

public section

namespace Cslib.Complexity.FineExpLazyDiagonal

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Certificate length on words of length `m`: `2 ^ (m - e * Nat.size (m + 1))`, which is
`Θ(2 ^ m / (m + 1) ^ e)` and an exact power of two so it can be constructed in unary in time
`O(2 ^ m)`. -/
@[expose] def certLen (e m : ℕ) : ℕ :=
  2 ^ (m - e * Nat.size (m + 1))

/-- Step budget on input `y` (independent of the certificate `v`): when `|v| = certLen e |y|`, this
equals `((encProd encBits encBits (y, v)).length + 1) * (Nat.size (|y| + 1) + 1)`, which
eventually dominates every linear multiple of the pair length while remaining computable in
polynomial time in `|y|` alone. -/
@[expose] def budget (e : ℕ) (y _ : List Bool) : ℕ :=
  (2 * y.length + 2 + certLen e y.length) * (Nat.size (y.length + 1) + 1)

/-- Encoding of `((code, clockSrc), (word, cert))` passed to the windowed universal simulator:
two framed bit-string pairs, each encoded by `encProd encBits encBits`. -/
abbrev encWindowedInput :
    ((List Bool × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
  encProd (encProd encBits encBits) (encProd encBits encBits)

/-- For `e ≥ 1`, `(m - e * Nat.size (m + 1) + 1) * certLen e m ≤ 2 ^ m`. -/
private theorem certExp_mul_certLen_le {e : ℕ} (he : 1 ≤ e) (m : ℕ) :
    (m - e * Nat.size (m + 1) + 1) * certLen e m ≤ 2 ^ m := by
  unfold certLen
  by_cases h : e * Nat.size (m + 1) ≤ m
  · have h1 : m - e * Nat.size (m + 1) + 1 ≤ m + 1 := by omega
    have h2 : m + 1 < 2 ^ Nat.size (m + 1) := Nat.lt_size_self (m + 1)
    have h3 : 2 ^ Nat.size (m + 1) ≤ 2 ^ (e * Nat.size (m + 1)) :=
      Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_mul_of_pos_left _ he)
    calc (m - e * Nat.size (m + 1) + 1) * 2 ^ (m - e * Nat.size (m + 1))
        ≤ 2 ^ (e * Nat.size (m + 1)) * 2 ^ (m - e * Nat.size (m + 1)) :=
          Nat.mul_le_mul_right _ (h1.trans (h2.le.trans h3))
      _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le h]
  · have h0 : m - e * Nat.size (m + 1) = 0 := by omega
    rw [h0, zero_add, pow_zero, mul_one]
    exact Nat.one_le_two_pow

/-- For `d ≤ e`, `(m + 2) ^ d * certLen e m ≤ (m + 2) ^ d + 2 ^ m`. -/
private theorem pow_mul_certLen_le {e d : ℕ} (hed : d ≤ e) (m : ℕ) :
    (m + 2) ^ d * certLen e m ≤ (m + 2) ^ d + 2 ^ m := by
  unfold certLen
  by_cases h : e * Nat.size (m + 1) ≤ m
  · have h1 : m + 2 ≤ 2 ^ Nat.size (m + 1) := Nat.lt_size_self (m + 1)
    have h2 : (m + 2) ^ d ≤ 2 ^ (e * Nat.size (m + 1)) :=
      calc (m + 2) ^ d ≤ (2 ^ Nat.size (m + 1)) ^ d := Nat.pow_le_pow_left h1 d
        _ = 2 ^ (d * Nat.size (m + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (e * Nat.size (m + 1)) :=
            Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.mul_le_mul_right _ hed)
    have h3 : (m + 2) ^ d * 2 ^ (m - e * Nat.size (m + 1)) ≤ 2 ^ m :=
      calc (m + 2) ^ d * 2 ^ (m - e * Nat.size (m + 1))
          ≤ 2 ^ (e * Nat.size (m + 1)) * 2 ^ (m - e * Nat.size (m + 1)) :=
            Nat.mul_le_mul_right _ h2
        _ = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le h]
    omega
  · have h0 : m - e * Nat.size (m + 1) = 0 := by omega
    rw [h0, pow_zero, mul_one]
    exact Nat.le_add_right _ _

/-- The unary exponent `(x.length + shift) - e * Nat.size (x.length + shift + 1)` is
polynomial-time from `x`. -/
theorem computableInPolyTime_certExp (e shift : ℕ) :
    ComputableInPolyTime
      (fun x : List Bool => (x.length + shift) - e * Nat.size (x.length + shift + 1))
      encBits encUnary := by
  polytime

/-- The binary step budget `budget e y []` is polynomial-time in `y` alone. -/
theorem computableInPolyTime_budgetOfY (e : ℕ) :
    ComputableInPolyTime (fun y : List Bool => budget e y []) encBits encNat := by
  polytime [budget, certLen]

/-- For `1 ≤ e`, `certLen e (x.length + shift)` is constructible in unary in `O(2 ^ x.length)`
time and space. -/
theorem exists_computableInO_certLen {e : ℕ} (he : 1 ≤ e) (shift : ℕ) :
    ∃ CT CS : ℕ, ComputableInOWithOutput (fun x : List Bool => certLen e (x.length + shift))
      encBits encUnary (fun x => CT * 2 ^ x.length) (fun x => CS * 2 ^ x.length) := by
  obtain ⟨Te, Se, hTe, hSe, hExpO⟩ := (computableInPolyTime_certExp e shift).exists_computableInO
  obtain ⟨CTe, hCTe⟩ := PolyBounded.exists_le_mul_two_pow hTe
  obtain ⟨CSe, hCSe⟩ := PolyBounded.exists_le_mul_two_pow hSe
  refine ⟨CTe + 2 ^ shift, CSe + 2 ^ shift,
    ((ComputableInOWithOutput.unary_two_pow.comp hExpO).mono_le (fun x => ?_)
      (fun x => ?_)).of_enc_eq
      fun _ => rfl⟩
  · have h1 := hCTe x
    have h2 := certExp_mul_certLen_le he (x.length + shift)
    simp only [encBits_apply] at h1 ⊢
    unfold certLen at h2
    rw [pow_add] at h2
    have : (CTe + 2 ^ shift) * 2 ^ x.length = CTe * 2 ^ x.length + 2 ^ x.length * 2 ^ shift := by
      ring
    omega
  · have h1 := hCSe x
    have h2 : certLen e (x.length + shift) ≤ 2 ^ x.length * 2 ^ shift := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le _ _)
    simp only [encBits_apply] at h1 ⊢
    unfold certLen at h2
    have : (CSe + 2 ^ shift) * 2 ^ x.length = CSe * 2 ^ x.length + 2 ^ x.length * 2 ^ shift := by
      ring
    omega

/-- Pure arithmetic kernel bounding the `O(t log t)` windowed universal simulation cost. -/
private theorem windowedAccepts_arith (ce cO N A B D dlen Mlen Nl Bl Y E : ℕ)
    (hDlen : dlen ≤ ce * D) (hM : Mlen ≤ 1) (hNl : Nl ≤ 3 * N) (hBl : Bl ≤ Y)
    (hYpos : 1 ≤ Y)
    (hE : E ≤ cO * (N + A + (N + (N + B)) +
      ((2 * dlen + 1 + (2 * Nl + 1 + Bl)) + (dlen + Mlen + 2) ^ 6 * Y) + 1)) :
    (N + A + (N + (N + B)) +
      ((2 * dlen + 1 + (2 * Nl + 1 + Bl)) + (dlen + Mlen + 2) ^ 6 * Y)) + E + 1 ≤
      (34 * (cO + 1) * (ce + 3) ^ 6 + 64) * (N + A + B + (D + 1) ^ 6 * Y + 1) := by
  set W := N + A + B + (D + 1) ^ 6 * Y
  set P := (ce + 3) ^ 6
  set U := P * (W + 1)
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hceP : ce ≤ P := (by omega : ce ≤ ce + 3).trans (Nat.le_self_pow (by decide) _)
  have hDM : dlen + Mlen + 2 ≤ (ce + 3) * (D + 1) := by nlinarith
  have hUterm : (dlen + Mlen + 2) ^ 6 * Y ≤ P * ((D + 1) ^ 6 * Y) := by
    calc (dlen + Mlen + 2) ^ 6 * Y
        ≤ ((ce + 3) * (D + 1)) ^ 6 * Y := Nat.mul_le_mul_right Y (Nat.pow_le_pow_left hDM 6)
      _ = P * ((D + 1) ^ 6 * Y) := by rw [mul_pow, mul_assoc]
  have hD6Y : D ≤ (D + 1) ^ 6 * Y :=
    ((Nat.le_succ D).trans (Nat.le_self_pow (by decide) _)).trans (Nat.le_mul_of_pos_right _ hYpos)
  have h2dlen : dlen ≤ U :=
    hDlen.trans ((Nat.mul_le_mul hceP hD6Y).trans (Nat.mul_le_mul_left P (by omega)))
  have hUterm' : (dlen + Mlen + 2) ^ 6 * Y ≤ U :=
    hUterm.trans (Nat.mul_le_mul_left P (by omega))
  have hBlW : Bl ≤ W := by
    have hYle : Y ≤ (D + 1) ^ 6 * Y :=
      Nat.le_mul_of_pos_left Y (Nat.pow_pos (show 0 < D + 1 by omega))
    omega
  have hWU : W + 1 ≤ U := Nat.le_mul_of_pos_left (W + 1) h1P
  have hCore : N + A + (N + (N + B)) +
      ((2 * dlen + 1 + (2 * Nl + 1 + Bl)) + (dlen + Mlen + 2) ^ 6 * Y) ≤ 20 * U := by omega
  have hE2 : E ≤ 20 * (cO * U) + cO := by
    have := hE.trans (Nat.mul_le_mul_left cO (by omega : _ ≤ 20 * U + 1))
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm cO 20, Nat.mul_assoc] at this
    exact this
  have hcOU : cO ≤ cO * U := Nat.le_mul_of_pos_right _ (Nat.mul_pos h1P (Nat.succ_pos W))
  have h4 : (34 * (cO + 1) * P + 64) * (W + 1) = 34 * (cO * U) + 34 * U + 64 * (W + 1) := by
    dsimp only [U]
    ring
  omega

-- Compose through the named decoder and windowed simulator without unfolding them during `omega`.
attribute [local irreducible] ComputableInOWithOutput Universal.decodeDesc Universal.eDesc in
/-- **Fast `lazyAccepts` simulation** via the `O(t log t)` windowed universal machine: on input
`((code, clockSrc), (word, cert))`, the simulation runs in time and space
`O(|enc| + (|code| + 1) ^ dd + (|clockSrc| + 1) ^ db +
((|code| + 1) ^ ed + 1) ^ 6 * (budget e clockSrc [] + 1) * (log₂ (budget e clockSrc [] + 1) + 1))`,
with no quadratic dependence on `|cert|`. -/
theorem exists_computableInO_windowedLazyAccepts :
    ∃ dd ed : ℕ, ∀ e : ℕ, ∃ db : ℕ,
      ComputableInOWithOutput
        (fun q : (List Bool × List Bool) × (List Bool × List Bool) =>
          Diagonal.lazyAccepts (fun _ _ => budget e q.1.2 []) q.1.1 q.2.1 q.2.2)
        encWindowedInput encBool
        (fun q => (encWindowedInput q).length + (q.1.1.length + 1) ^ dd + (q.1.2.length + 1) ^ db +
          ((q.1.1.length + 1) ^ ed + 1) ^ 6 *
            ((budget e q.1.2 [] + 1) * (Nat.log 2 (budget e q.1.2 [] + 1) + 1)))
        (fun q => (encWindowedInput q).length + (q.1.1.length + 1) ^ dd + (q.1.2.length + 1) ^ db +
          ((q.1.1.length + 1) ^ ed + 1) ^ 6 *
            ((budget e q.1.2 [] + 1) * (Nat.log 2 (budget e q.1.2 [] + 1) + 1))) := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨ce, hce⟩ := hdec.2
  refine ⟨dd, ed, fun e => ?_⟩
  obtain ⟨db, _, hbud⟩ := (computableInPolyTime_budgetOfY e).exists_degree
  refine ⟨db, ?_⟩
  have hfst := ComputableInOWithOutput.fst (encProd encBits encBits) (encProd encBits encBits)
  have hsnd := ComputableInOWithOutput.snd (encProd encBits encBits) (encProd encBits encBits)
  have hdesc := hdec.inO.comp ((ComputableInOWithOutput.fst encBits encBits).comp_linear hfst)
  have hword : ComputableInOWithOutput (fun q : (List Bool × List Bool) × (List Bool × List Bool) =>
      delimit q.2.1 ++ q.2.2) encWindowedInput encBits
      (fun q => (encWindowedInput q).length) (fun q => (encWindowedInput q).length) :=
    hsnd.of_enc_eq fun _ => rfl
  have hsym := Universal.computableInO_map_eBit.comp_linear hword
  have hclock := hbud.inO.comp ((ComputableInOWithOutput.snd encBits encBits).comp_linear hfst)
  have hU := computableInO_universal_nlogn.comp (hdesc.prod (hsym.prod hclock))
  have hv := Diagonal.computableInO_verdict_linear.comp hU
  have hnot := (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
    (fun b : Bool => !b)).inO_one.comp hv
  obtain ⟨cO, hcO⟩ := hU.length_le
  refine (hnot.mono (34 * (cO + 1) * (ce + 3) ^ 6 + 64) (fun q => ?_) (fun q => ?_)).of_enc_eq
    fun _ => rfl
  all_goals
    have hO := hcO q
    simp only [Function.comp_apply, encBits_apply, encBool_apply, List.length_singleton,
      encWindowedInput] at hO ⊢
    set N := (encProd (encProd encBits encBits) (encProd encBits encBits) q).length
    set w := (delimit q.2.1 ++ q.2.2).map eBit
    set B := budget e q.1.2 []
    set Y := (B + 1) * (Nat.log 2 (B + 1) + 1)
    have hDlen : descLen (decodeDesc q.1.1) ≤ ce * (q.1.1.length + 1) ^ ed := by
      simpa only [descLen, encBits_apply] using hce q.1.1
    have hM : listMax id w ≤ 1 := listMax_le fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      cases b <;> decide
    have hNl : (encList encUnary w).length ≤ 3 * N := by
      have h1 : (encList encUnary w).length ≤ 3 * (delimit q.2.1 ++ q.2.2).length :=
        length_encList_map_eBit_le _
      have h2 : (delimit q.2.1 ++ q.2.2).length ≤ N :=
        length_le_encProd_right (encProd encBits encBits) (encProd encBits encBits) q
      omega
    have hBl : (encNat B).length ≤ Y := (length_encNat_le_self B).trans
      ((Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have heIn_eq : (eIn (decodeDesc q.1.1, w, B)).length =
        2 * descLen (decodeDesc q.1.1) + 1 +
          (2 * (encList encUnary w).length + 1 + (encNat B).length) := by
      simp only [eIn, length_encProd, descLen]
    rw [heIn_eq] at hO ⊢
    have hE : (eOut (universal (decodeDesc q.1.1, w, B))).length ≤
        cO * (N + (q.1.1.length + 1) ^ dd + (N + (N + (q.1.2.length + 1) ^ db)) +
          ((2 * descLen (decodeDesc q.1.1) + 1 + (2 * (encList encUnary w).length + 1 +
            (encNat B).length)) + (descLen (decodeDesc q.1.1) + listMax id w + 2) ^ 6 * Y) + 1) :=
      hO.trans (Nat.mul_le_mul_left cO (by omega))
    have hArith := windowedAccepts_arith ce cO N ((q.1.1.length + 1) ^ dd)
      ((q.1.2.length + 1) ^ db) ((q.1.1.length + 1) ^ ed) (descLen (decodeDesc q.1.1))
      (listMax id w) (encList encUnary w).length (encNat B).length Y
      (eOut (universal (decodeDesc q.1.1, w, B))).length hDlen hM hNl hBl
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hE
    omega

/-- Bound the dominant windowed universal-simulation term at input length `y.length` when
`codeLen ≤ y.length` and `6 * ed + 3 ≤ e`. -/
theorem windowedSim_mainTerm_le {e ed codeLen : ℕ} {y v : List Bool}
    (he : 6 * ed + 3 ≤ e) (hcode : codeLen ≤ y.length) :
    ((codeLen + 1) ^ ed + 1) ^ 6 *
      ((budget e y v + 1) * (Nat.log 2 (budget e y v + 1) + 1)) ≤
      2560 * ((y.length + 2) ^ (6 * ed + 3) + 2 ^ y.length) := by
  set m := y.length with hm
  set V := certLen e m with hVdef
  have hV1 : 1 ≤ V := Nat.one_le_two_pow
  have hVle : V ≤ 2 ^ m := Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le _ _)
  have hD6 : ((codeLen + 1) ^ ed + 1) ^ 6 ≤ 64 * (m + 2) ^ (6 * ed) := by
    have hDed : (codeLen + 1) ^ ed + 1 ≤ 2 * (m + 2) ^ ed := by
      have hpow := Nat.pow_le_pow_left (show codeLen + 1 ≤ m + 2 by omega) ed
      have hpos : 1 ≤ (m + 2) ^ ed := Nat.one_le_pow _ _ (by omega)
      omega
    calc ((codeLen + 1) ^ ed + 1) ^ 6
        ≤ (2 * (m + 2) ^ ed) ^ 6 := Nat.pow_le_pow_left hDed 6
      _ = 64 * (m + 2) ^ (6 * ed) := by
          rw [mul_pow, ← pow_mul, mul_comm ed 6]
          norm_num
  have hbud_le : budget e y v + 1 ≤ 8 * (m + 2) ^ 2 * V := by
    have hsz : Nat.size (m + 1) + 1 ≤ 2 * (m + 2) := by
      have : Nat.size (m + 1) ≤ m + 1 := Nat.size_le.2 Nat.lt_two_pow_self
      omega
    have hlin : 2 * m + 2 + V ≤ 3 * (m + 2) * V := by
      have h3 : 2 * m + 2 ≤ 2 * (m + 2) * V :=
        (by omega : 2 * m + 2 ≤ 2 * (m + 2)).trans (Nat.le_mul_of_pos_right _ hV1)
      have h4 : V ≤ (m + 2) * V := Nat.le_mul_of_pos_left V (by omega)
      have : 3 * (m + 2) * V = 2 * (m + 2) * V + (m + 2) * V := by ring
      omega
    have hprod := Nat.mul_le_mul hlin hsz
    have hpos : 1 ≤ (m + 2) ^ 2 * V := Nat.mul_pos (Nat.pow_pos (by omega)) hV1
    have : 8 * (m + 2) ^ 2 * V = (3 * (m + 2) * V) * (2 * (m + 2)) + 2 * ((m + 2) ^ 2 * V) := by
      ring
    rw [budget, ← hm, ← hVdef]
    omega
  have hlog_le : Nat.log 2 (budget e y v + 1) + 1 ≤ 5 * (m + 2) := by
    have hpow8 : 8 * (m + 2) ^ 2 * V ≤ 2 ^ (3 * m + 8) := by nat_log
    have : Nat.log 2 (budget e y v + 1) < 5 * (m + 2) := by nat_log
    omega
  have hprod := Nat.mul_le_mul hD6 (Nat.mul_le_mul hbud_le hlog_le)
  have hrw : 64 * (m + 2) ^ (6 * ed) * (8 * (m + 2) ^ 2 * V * (5 * (m + 2))) =
      2560 * ((m + 2) ^ (6 * ed + 3) * V) := by
    rw [show 6 * ed + 3 = 6 * ed + 2 + 1 by omega, pow_succ, pow_add]
    ring
  calc _ ≤ 2560 * ((m + 2) ^ (6 * ed + 3) * V) := by rwa [← hrw]
    _ ≤ 2560 * ((m + 2) ^ (6 * ed + 3) + 2 ^ m) :=
        Nat.mul_le_mul_left 2560 (pow_mul_certLen_le he m)

/-! ### Universal `NTIME (2 ^ n)` language with `O(log |x|)`-padded universality -/

/-- Simulation step of `univVerifier`: decode `undelimit p.1`, extract `dropDelimited² p.1`,
and run `Diagonal.lazyAccepts` with `budget e p.1 []`. -/
private def univSim (e : ℕ) (p : List Bool × List Bool) : Bool :=
  Diagonal.lazyAccepts (fun _ _ => budget e p.1 []) (undelimit p.1)
    (dropDelimited (dropDelimited p.1)) p.2

/-- Verifier of the universal `NTIME (2 ^ n)` language: guards description size by `shortDesc`. -/
private def univVerifier (e : ℕ) (p : List Bool × List Bool) : Bool :=
  if Diagonal.shortDesc p.1 then univSim e p else false

/-- One fixed universal language in `NTIME (2 ^ n)`. -/
def univLang (e : ℕ) : Set (List Bool) :=
  {y | ∃ v : List Bool, v.length = certLen e y.length ∧ univVerifier e (y, v) = true}

/-- Embed an instance `x` for a machine description `code` with `O(log |x|)` padding bits. -/
@[expose] def embed (e : ℕ) (code x : List Bool) : List Bool :=
  delimit code ++ delimit (List.replicate ((e + 1) * Nat.log 2 (x.length + 2)) false) ++ x

private theorem mul_log_le_add_two {A n : ℕ} (hn : 2 ^ max A 4 ≤ n + 2) :
    A * Nat.log 2 (n + 2) ≤ n + 2 := by
  set m := Nat.log 2 (n + 2)
  have hm : max A 4 ≤ m := Nat.le_log_of_pow_le Nat.one_lt_two hn
  have h1 : A * m ≤ m ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right m (by omega)
  exact (h1.trans (Nat.sq_le_two_pow (by omega))).trans (Nat.pow_log_le_self 2 (by omega))

attribute [local irreducible] ComputableInOWithOutput in
private theorem exists_computableInO_univSim :
    ∃ dd ed : ℕ, ∀ e : ℕ, ∃ db : ℕ,
      ComputableInOWithOutput (univSim e) (encProd encBits encBits) encBool
        (fun p => (encProd encBits encBits p).length + ((undelimit p.1).length + 1) ^ dd +
          (p.1.length + 1) ^ db +
          (((undelimit p.1).length + 1) ^ ed + 1) ^ 6 *
            ((budget e p.1 [] + 1) * (Nat.log 2 (budget e p.1 [] + 1) + 1)))
        (fun p => (encProd encBits encBits p).length + ((undelimit p.1).length + 1) ^ dd +
          (p.1.length + 1) ^ db +
          (((undelimit p.1).length + 1) ^ ed + 1) ^ 6 *
            ((budget e p.1 [] + 1) * (Nat.log 2 (budget e p.1 [] + 1) + 1))) := by
  obtain ⟨dd, ed, hwin⟩ := exists_computableInO_windowedLazyAccepts
  refine ⟨dd, ed, fun e => ?_⟩
  obtain ⟨db, hacc⟩ := hwin e
  have hfst := ComputableInOWithOutput.fst encBits encBits
  have hsnd := ComputableInOWithOutput.snd encBits encBits
  have hund :
    ComputableInOWithOutput undelimit encBits encBits (fun y => y.length) (fun y => y.length) :=
    ComputableInOWithOutput.of_linear (.of_undelimit fun _ => rfl)
  have hdrop : ComputableInOWithOutput dropDelimited encBits encBits
      (fun y => y.length) (fun y => y.length) :=
    ComputableInOWithOutput.of_linear (.of_dropDelimited fun _ => rfl)
  have hmap := ((hund.comp_linear hfst).prod hfst).prod
    ((hdrop.comp_linear (hdrop.comp_linear hfst)).prod hsnd)
  refine ⟨db, ((hacc.comp hmap).mono 10 (fun p => ?_) (fun p => ?_)).of_enc_eq fun _ => rfl⟩
  all_goals
    have h1 := length_undelimit_le p.1
    have h2 := length_dropDelimited_le (dropDelimited p.1)
    have h3 := length_dropDelimited_le p.1
    have hlen : (encWindowedInput ((undelimit p.1, p.1),
        (dropDelimited (dropDelimited p.1), p.2))).length ≤
        4 * (encProd encBits encBits p).length := by
      enc_len [encWindowedInput]
    dsimp only [Function.comp_apply] at *
    omega

/-- **One fixed universal language lies in `NTIME (2 ^ n)`.** -/
theorem exists_univLang_mem_NTIME :
    ∃ e : ℕ, 1 ≤ e ∧ univLang e ∈ NTIME encBits (fun n => 2 ^ n) := by
  obtain ⟨dd, ed, hsim_all⟩ := exists_computableInO_univSim
  set e := 6 * ed + 3
  obtain ⟨db, hsim⟩ := hsim_all e
  obtain ⟨CT, CS, hℓ⟩ := exists_computableInO_certLen (e := e) (by omega) 0
  have hc₀ :=
    Diagonal.computableInO_shortDesc.comp_linear (ComputableInOWithOutput.fst encBits encBits)
  have hV := hc₀.ite hsim (ComputableInOWithOutput.const (encIn := encProd encBits encBits)
    (encMid := encBool) false)
  obtain ⟨Cdd, hCdd⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun m => (m + 1) ^ dd) (by fun_prop)
  obtain ⟨Cdb, hCdb⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun m => (m + 1) ^ db) (by fun_prop)
  obtain ⟨Csim, hCsim⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun m => (m + 2) ^ (6 * ed + 3)) (by fun_prop)
  refine ⟨e, by omega, setOf_exists_mem_NTIME hℓ hV
    (C := 1 + CT + 4 + (4 + Cdd + Cdb + 2560 * Csim + 2560)) fun y v hv => ?_⟩
  have hm2m : y.length + 1 ≤ 2 ^ y.length := Nat.lt_two_pow_self
  have hVle : v.length ≤ 2 ^ y.length :=
    hv.le.trans (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le _ _))
  have hlen : (encProd encBits encBits (y, v)).length ≤ 4 * 2 ^ y.length := by enc_len
  simp only [encBits_apply, Function.comp_apply]
  have hsum : (1 + CT + 4 + (4 + Cdd + Cdb + 2560 * Csim + 2560)) * 2 ^ y.length =
      2 ^ y.length + CT * 2 ^ y.length + 4 * 2 ^ y.length +
        (4 + Cdd + Cdb + 2560 * Csim + 2560) * 2 ^ y.length := by ring
  split_ifs with hs
  · have hsh : 2 ^ (undelimit y).length ≤ y.length := of_decide_eq_true hs
    have h2 : ((undelimit y).length + 1) ^ dd ≤ Cdd * 2 ^ y.length :=
      (hCdd _).trans (Nat.mul_le_mul_left _ (hsh.trans (by omega)))
    have h3 : (y.length + 1) ^ db ≤ Cdb * 2 ^ y.length := hCdb y.length
    have h4 := windowedSim_mainTerm_le (e := e) (ed := ed) (codeLen := (undelimit y).length)
      (y := y) (v := []) le_rfl (Nat.lt_two_pow_self.le.trans hsh)
    have h5 := hCsim y.length
    have heq : (4 + Cdd + Cdb + 2560 * Csim + 2560) * 2 ^ y.length =
        4 * 2 ^ y.length + Cdd * 2 ^ y.length + Cdb * 2 ^ y.length +
          2560 * (Csim * 2 ^ y.length + 2 ^ y.length) := by ring
    omega
  · have h4g : 4 * 2 ^ y.length ≤ (4 + Cdd + Cdb + 2560 * Csim + 2560) * 2 ^ y.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Exact length of the `O(log |x|)`-padded embedding `embed e code x`. -/
theorem length_embed (e : ℕ) (code x : List Bool) :
    (embed e code x).length =
      x.length + 2 * (e + 1) * Nat.log 2 (x.length + 2) + (2 * code.length + 2) := by
  simp only [embed, List.length_append, length_delimit, List.length_replicate]
  ring

/-- The padded embedding `embed e code` is computable in polynomial time. -/
theorem computableInPolyTime_embed (e : ℕ) (code : List Bool) :
    ComputableInPolyTime (embed e code) encBits encBits := by
  polytime [embed]

/-- On long inputs `x`, `certLen e (embed e code x).length` dominates `cL * 2 ^ |x| + cL`. -/
private theorem embed_certLen_ge {e cL : ℕ} {code x : List Bool}
    (h1 : 2 ^ max (2 * (e + 1)) 4 ≤ x.length + 2)
    (h2 : 2 * code.length + 2 ≤ x.length)
    (h3 : 2 ^ (3 * e + Nat.size (2 * cL + 2)) ≤ x.length + 2) :
    cL * 2 ^ x.length + cL ≤ certLen e (embed e code x).length := by
  set A := 2 * (e + 1)
  set y := embed e code x
  have hy_len : y.length = x.length + A * Nat.log 2 (x.length + 2) + (2 * code.length + 2) :=
    length_embed e code x
  have hAlog : A * Nat.log 2 (x.length + 2) ≤ x.length + 2 := mul_log_le_add_two h1
  have hy_upper : y.length + 1 ≤ 4 * (x.length + 2) := by omega
  have hsize_y : Nat.size (y.length + 1) ≤ Nat.log 2 (x.length + 2) + 3 := by
    have hs1 := Nat.size_le_size hy_upper
    have hs2 := Nat.size_eq_log_two_add_one (by omega : 4 * (x.length + 2) ≠ 0)
    have hs3 : Nat.log 2 (4 * (x.length + 2)) = Nat.log 2 (x.length + 2) + 2 := by
      rw [show 4 * (x.length + 2) = (x.length + 2) * 2 * 2 by ring,
        Nat.log_mul_base Nat.one_lt_two (by omega),
        Nat.log_mul_base Nat.one_lt_two (by omega)]
    omega
  have hlog_ge : 3 * e + Nat.size (2 * cL + 2) ≤ Nat.log 2 (x.length + 2) :=
    Nat.le_log_of_pow_le Nat.one_lt_two h3
  have hexp : x.length + Nat.size (2 * cL + 2) ≤ y.length - e * Nat.size (y.length + 1) := by
    have hmul : e * Nat.size (y.length + 1) ≤ e * Nat.log 2 (x.length + 2) + 3 * e := by
      have := Nat.mul_le_mul_left e hsize_y
      rw [Nat.mul_add, Nat.mul_comm e 3] at this
      exact this
    have hA_ge : (e + 1) * Nat.log 2 (x.length + 2) ≤ A * Nat.log 2 (x.length + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have : (e + 1) * Nat.log 2 (x.length + 2) =
        e * Nat.log 2 (x.length + 2) + Nat.log 2 (x.length + 2) := by ring
    omega
  have hpow := Nat.pow_le_pow_right Nat.one_lt_two.le hexp
  rw [pow_add] at hpow
  have hsz := Nat.lt_size_self (2 * cL + 2)
  have h2pow : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hlin : cL * 2 ^ x.length + cL ≤ 2 ^ x.length * (2 * cL + 2) := by nlinarith
  exact hlin.trans ((Nat.mul_le_mul_left _ hsz.le).trans hpow)

/-- **Universality of `univLang e`**: every `L ∈ NTIME (2 ^ n)` embeds into `univLang e` on all
sufficiently long inputs via `embed e code`. -/
theorem exists_embed_of_mem_NTIME (e : ℕ) {L : Set (List Bool)}
    (hL : L ∈ NTIME encBits (fun n => 2 ^ n)) :
    ∃ (code : List Bool) (N₀ : ℕ), ∀ x : List Bool, N₀ ≤ x.length →
      (x ∈ L ↔ embed e code x ∈ univLang e) := by
  obtain ⟨V, cL, hV, hmem⟩ := exists_verifier_of_mem_NTIME hL
  obtain ⟨c', ⟨k, State, hfin, tm, htm⟩, -⟩ := hV
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  set code := eDesc (desc eS eBit tm)
  set N₀ := max (2 ^ max (2 * (e + 1)) 4) (max (2 * code.length + 2)
    (max (2 ^ code.length) (max (2 ^ c') (2 ^ (3 * e + Nat.size (2 * cL + 2))))))
  refine ⟨code, N₀, fun x hx => ?_⟩
  set y := embed e code x
  have hy_ge : x.length ≤ y.length := by
    have : y.length =
        x.length + 2 * (e + 1) * Nat.log 2 (x.length + 2) + (2 * code.length + 2) :=
      length_embed e code x
    omega
  have hcert_ge : cL * 2 ^ x.length + cL ≤ certLen e y.length :=
    embed_certLen_ge (by omega) (by omega) (by omega)
  have hund : undelimit y = code := by
    simp [y, embed, List.append_assoc, undelimit_delimit_append]
  have hdrop : dropDelimited (dropDelimited y) = x := by
    simp [y, embed, List.append_assoc, dropDelimited_delimit_append]
  have hshort : Diagonal.shortDesc y = true := by
    rw [Diagonal.shortDesc, decide_eq_true_eq, hund]
    omega
  have hc'_le : c' ≤ Nat.size (y.length + 1) + 1 := by
    have := Nat.lt_size.mpr (show 2 ^ c' ≤ y.length + 1 by omega)
    omega
  rw [hmem x (certLen e y.length) hcert_ge]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have hbudget : c' * ((encProd encBits encBits (x, v)).length + 1) ≤ budget e y [] := by
    have hlen : (encProd encBits encBits (x, v)).length + 1 ≤
        2 * y.length + 2 + certLen e y.length := by enc_len [hv]
    rw [budget, Nat.mul_comm (2 * y.length + 2 + certLen e y.length)]
    exact Nat.mul_le_mul hc'_le hlen
  obtain ⟨hhalt, hout⟩ := (htm (x, v)).runFrom_of_le hbudget
  simp only [encProd_apply, encBits_apply, encBool_apply] at hhalt hout
  have hsim : univVerifier e (y, v) = V (x, v) := by
    simp only [univVerifier, hshort, ↓reduceIte, univSim, hund, hdrop, code]
    exact Diagonal.lazyAccepts_desc eS tm (fun _ _ => budget e y []) x v (V (x, v)) hhalt hout
  rw [hsim]

/-- Length and logarithmic-slack bounds for `embed e code x` above the threshold `M`. -/
theorem embed_width_bounds {e slack : ℕ} {code x : List Bool}
    (hN : max (2 ^ max (4 * (e + 1)) 4)
      (max (4 * code.length + 8) (2 ^ (2 * code.length + 7 + slack))) ≤ x.length) :
    (embed e code x).length + 1 ≤ 2 * (x.length + 1) ∧
    (embed e code x).length + 5 * Nat.log 2 ((embed e code x).length + 2) + slack ≤
      x.length + (2 * e + 8) * Nat.log 2 (x.length + 2) := by
  set A := 2 * (e + 1)
  have hlen : (embed e code x).length =
      x.length + A * Nat.log 2 (x.length + 2) + (2 * code.length + 2) :=
    length_embed e code x
  have h2A : 2 * (A * Nat.log 2 (x.length + 2)) ≤ x.length + 2 := by
    have := mul_log_le_add_two (show 2 ^ max (4 * (e + 1)) 4 ≤ x.length + 2 by omega)
    have h4A : 4 * (e + 1) = 2 * A := by
      dsimp only [A]
      ring
    rwa [h4A, Nat.mul_assoc] at this
  have hy1 : (embed e code x).length + 1 ≤ 2 * (x.length + 1) := by omega
  have hy2 : (embed e code x).length + 2 ≤ 2 * (x.length + 2) := by omega
  have hlog_y : Nat.log 2 ((embed e code x).length + 2) ≤ Nat.log 2 (x.length + 2) + 1 := by
    calc Nat.log 2 ((embed e code x).length + 2)
        ≤ Nat.log 2 (2 * (x.length + 2)) := Nat.log_mono_right hy2
      _ = Nat.log 2 (x.length + 2) + 1 := by
          rw [mul_comm, Nat.log_mul_base Nat.one_lt_two (by omega)]
  have hslack : 2 * code.length + 7 + slack ≤ Nat.log 2 (x.length + 2) :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  have hcoef : (2 * e + 8) * Nat.log 2 (x.length + 2) =
      A * Nat.log 2 (x.length + 2) + 5 * Nat.log 2 (x.length + 2) + Nat.log 2 (x.length + 2) := by
    dsimp only [A]
    ring
  exact ⟨hy1, by omega⟩

end Cslib.Complexity.FineExpLazyDiagonal

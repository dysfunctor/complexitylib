/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedDensityExponent
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Computability.Complexity.FineGrained.ArbitraryDensityCounter
import CslibFrontier.Computability.Complexity.FineGrained.ContractionCounting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.PolyTime.CNF.DeclaredInput
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.PolyTime

/-!
# Both resource bounds of Theorem 1.1

Theorem 1.1 of [OpenAI2026ETH] (`main_full_version.tex`, lines 73–85, at `7ef5c0cc5c`) gives one
deterministic counter two running times. On every `k`-CNF with `n ≥ 20` declared variables and
`m` clauses the time is `(n + m) ^ O_k(1) · 2 ^ O_k(n log log n / √log n)`. For each fixed
`D`, on the inputs with `m ≤ D n` the same counter runs in
`(n + m) ^ O_{k,D}(1) · 2 ^ O_{k,D}(n / √log n)`. The last paragraph of
`quantitative-reduction.tex` (lines 363–369) obtains both bounds from one branch: use the clause
network when `m ≤ n ⌈log₂ ⌈log₂ n⌉⌉`, and parity queries otherwise. For each fixed `D` and all
large `n`, every `m ≤ D n` takes the clause-network branch, whose size is `O_D(n)`. If
`m ≤ D n` but that test fails, then `⌈log₂ ⌈log₂ n⌉⌉ < D`, so `n ≤ 2 ^ (2 ^ (D - 1))` and the
parity-query exponent is at most a `D`-dependent multiple of `n / √log n`.

`exists_theorem11Counter_boundedDensity` is that branch. The clause-network arm is
`ContractionCounting.exists_modelCounter_occurrences`, multiplied by `2 ^ (n - numVars)` so the
result counts declared variables. The other arm is
`ArbitraryDensityCounter.exists_arbitraryDensityCounter`.
`boundedDensityExponent` is the shifted `n / √log n`, with defining equation
`boundedDensityExponent_mul_sqrt_eq`.

To our knowledge this is a formalization of OpenAI's argument. Together with that
arbitrary-density counter it is the Appendix D.3 bound of Theorem 1.1.

The statement differs from the paper in ways the `O_{k,D}` absorbs, and in the following ways it
does not hide: `n` is encoded in unary (`encUnary`); an input that fails
`validDeclaredInput` returns `0`; logarithms are
natural and shifted by sixteen; the machine is a multi-tape Turing machine, as in
`exists_arbitraryDensityCounter`, rather than a bit-operation RAM; the clause network is the library
contraction (truncation `ℓ = 1`, modulus `2 ^ (3 N)`, exponent in the number of literal
occurrences), not a re-proof of Theorem D.1 at truncation `ℓ = n + 1`. The polynomial degree
does not depend on `D`.

## Main results

* `Cslib.Complexity.Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem 1.1 and the last
  paragraph of Appendix D.3 (`quantitative-reduction.tex`, lines 363–369, at `7ef5c0cc5c`).
-/

public section

namespace Cslib.Complexity.Theorem11BoundedDensity

open Cslib.Logic.PL Cslib.Logic.PL.CNF Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime SubexponentialSAT ContractionCounting

/-- Clause-network test of the single algorithm: a valid declared `k`-CNF with at most
`n ⌈log₂ ⌈log₂ n⌉⌉` clauses. -/
private def clauseNetworkBranch (k : ℕ) (x : ℕ × CNF ℕ) : Bool :=
  validDeclaredInput k x.1 x.2 &&
    decide (x.2.length ≤ x.1 * Nat.clog 2 (Nat.clog 2 x.1))

private theorem computableInPolyTime_clauseNetworkBranch (k : ℕ) :
    ComputableInPolyTime (clauseNetworkBranch k) (encProd encUnary encCNF) encBool := by
  have hvalid := computableInPolyTime_validDeclaredInput (P := ℕ) (encP := encUnary) k
    (id' (α := ℕ) (encIn := encUnary))
  have hrest : ComputableInPolyTime
      (fun x : ℕ × CNF ℕ =>
        decide (x.2.length ≤ x.1 * Nat.clog 2 (Nat.clog 2 x.1)))
      (encProd encUnary encCNF) encBool := by
    fun_prop
  unfold clauseNetworkBranch
  exact hvalid.bool_and' hrest

/-- `2 ^ (n - numVars φ)`, the factor from unused declared variables. -/
private def declaredShift (x : ℕ × CNF ℕ) : ℕ :=
  2 ^ (x.1 - x.2.numVars)

private theorem computableInPolyTime_declaredShift :
    ComputableInPolyTime declaredShift (encProd encUnary encCNF) encNat := by
  have hfst : ComputableInPolyTime (Prod.fst : ℕ × CNF ℕ → ℕ)
      (encProd encUnary encCNF) encUnary := by
    polytime
  have hnum := SAT.computableInPolyTime_numVars.comp
    (ComputableInPolyTime.snd (α := ℕ) (β := CNF ℕ) encUnary encCNF)
  unfold declaredShift
  exact binary_two_pow.comp (unary_sub' hfst hnum)

private theorem cast_two_pow_le {e : ℕ} {r : ℝ} (hr : (e : ℝ) ≤ r) :
    ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
  calc ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (e : ℕ) := by simp [Nat.cast_pow]
    _ = (2 : ℝ) ^ (e : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr

/-- `(guardLen) ^ d ≤ (n + m + 1) ^ encDeg` for a valid declared input with `n ≥ 20`. -/
private abbrev encDeg (k d : ℕ) : ℕ := 2 * ((10 * k + 14) * d)

/-- Length of a declared pair encoding, plus one. -/
private abbrev guardLen (x : ℕ × CNF ℕ) : ℕ :=
  (encProd encUnary encCNF x).length + 1

/-- Clause-network time, after the branch guard. -/
private abbrev clauseTimeExpr (AC eC dS dM : ℕ) (raw : ℕ × CNF ℕ → ℕ)
    (x : ℕ × CNF ℕ) : ℕ :=
  guardLen x ^ dS +
    ((encProd encUnary encCNF x).length +
      2 ^ (AC * (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) *
        ((encCNF x.2).length + 1) ^ eC) +
    ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM

/-- Clause-network workspace, after the branch guard. -/
private abbrev clauseSpaceExpr (dS bC dM : ℕ) (raw : ℕ × CNF ℕ → ℕ)
    (x : ℕ × CNF ℕ) : ℕ :=
  guardLen x ^ dS +
    ((encProd encUnary encCNF x).length + ((encCNF x.2).length + 1) ^ bC) +
    ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM

private theorem encPow_le {k d n : ℕ} {φ : CNF ℕ} (hL : 2 ≤ n + φ.length + 1)
    (hv : validDeclaredInput k n φ = true) :
    guardLen (n, φ) ^ d ≤ (n + φ.length + 1) ^ encDeg k d := by
  have hsquare : n + φ.length + 2 ≤ (n + φ.length + 1) ^ 2 := by
    rw [Nat.pow_two]
    exact (by omega : n + φ.length + 2 ≤ 2 * (n + φ.length + 1)).trans
      (Nat.mul_le_mul_right _ hL)
  have henc := (ArbitraryDensityCounter.enc_declared_le hv).trans
    (Nat.pow_le_pow_left hsquare _)
  calc guardLen (n, φ) ^ d
      ≤ (((n + φ.length + 1) ^ 2) ^ (10 * k + 14)) ^ d := Nat.pow_le_pow_left henc _
    _ = (n + φ.length + 1) ^ encDeg k d := by rw [← Nat.pow_mul, ← Nat.pow_mul]

private theorem mul_div_le_mul_div_add {A n s : ℕ} :
    A * n / s ≤ A * (n / s) + A :=
  Nat.mul_div_le_mul_div_add A n s

private theorem nat_time_le_rpow {T L E e : ℕ} {r : ℝ} (hT : T ≤ L ^ E * 2 ^ e)
    (hpow : ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ r) :
    (T : ℝ) ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ r := by
  calc (T : ℝ) ≤ ((L ^ E * 2 ^ e : ℕ) : ℝ) := by exact_mod_cast hT
    _ = ((L ^ E : ℕ) : ℝ) * ((2 ^ e : ℕ) : ℝ) := by simp [Nat.cast_mul]
    _ = ((L : ℕ) : ℝ) ^ E * ((2 ^ e : ℕ) : ℝ) := by simp [Nat.cast_pow]
    _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Polynomial degree budget, independent of the density `D`. -/
private abbrev room (k dG dS eC bC dM e11 a11 b11 : ℕ) : ℕ :=
  encDeg k 1 + encDeg k dG + encDeg k dS + encDeg k eC + encDeg k bC +
    (5 ^ dM + dM) + e11 + a11 + b11 + 1

/-- Encoding length, clause encoding, and the `(shift, count)` pair are polynomial in `n + m`. -/
private theorem clausePieces_le {k n dG dS dC dM E0 : ℕ} {φ : CNF ℕ} {raw : ℕ}
    (hsize : 2 ≤ n + φ.length + 1) (hv : validDeclaredInput k n φ = true)
    (hraw : raw = φ.modelCount)
    (hG : encDeg k dG ≤ E0) (hS : encDeg k dS ≤ E0) (h1 : encDeg k 1 ≤ E0)
    (hC : encDeg k dC ≤ E0) (hP : 5 ^ dM + dM ≤ E0) :
    guardLen (n, φ) ^ dG ≤ (n + φ.length + 1) ^ E0 ∧
      guardLen (n, φ) ^ dS ≤ (n + φ.length + 1) ^ E0 ∧
      (encProd encUnary encCNF (n, φ)).length ≤ (n + φ.length + 1) ^ E0 ∧
      ((encCNF φ).length + 1) ^ dC ≤ (n + φ.length + 1) ^ E0 ∧
      ((encProd encNat encNat (declaredShift (n, φ), raw)).length + 1) ^ dM ≤
        (n + φ.length + 1) ^ E0 := by
  set L := n + φ.length + 1
  have hpos : 0 < L := by dsimp [L]; omega
  have hL : 2 ≤ L := by simpa [L] using hsize
  have lift {d : ℕ} (hd : encDeg k d ≤ E0) : guardLen (n, φ) ^ d ≤ L ^ E0 :=
    (encPow_le (d := d) hL hv).trans (Nat.pow_le_pow_right hpos hd)
  have hlen : (encProd encUnary encCNF (n, φ)).length ≤ L ^ E0 := by
    have hbase : guardLen (n, φ) ≤ L ^ E0 := by simpa [Nat.pow_one] using lift h1
    exact (Nat.le_succ _).trans hbase
  have hc : ((encCNF φ).length + 1) ^ dC ≤ L ^ E0 := by
    have hle : (encCNF φ).length + 1 ≤ guardLen (n, φ) := by
      have hright := length_le_encProd_right encUnary encCNF (n, φ)
      simp only [guardLen] at hright ⊢
      omega
    exact (Nat.pow_le_pow_left hle dC).trans (lift hC)
  have hsub := (validDeclaredInput_eq_true_iff.mp hv).2
  have hnum : φ.numVars ≤ n := by
    simpa [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub
  have hshiftLen : (encNat (declaredShift (n, φ))).length ≤ n + 1 :=
    length_encNat_le_of_le_two_pow
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le n φ.numVars))
  have hrawLen : (encNat raw).length ≤ n + 1 :=
    length_encNat_le_of_le_two_pow (by
      rw [hraw]
      exact (φ.modelCount_le_two_pow_numVars).trans
        (Nat.pow_le_pow_right (by decide) hnum))
  have hpair : (encProd encNat encNat (declaredShift (n, φ), raw)).length + 1 ≤ 5 * L := by
    have hb1 : (declaredShift (n, φ)).bits.length ≤ n + 1 := by
      simpa [encNat] using hshiftLen
    have hb2 : raw.bits.length ≤ n + 1 := by simpa [encNat] using hrawLen
    rw [length_encProd, encNat]
    dsimp [L]
    omega
  have hpairE : ((encProd encNat encNat (declaredShift (n, φ), raw)).length + 1) ^ dM ≤
      L ^ E0 := by
    have hmul : (5 * L) ^ dM = 5 ^ dM * L ^ dM := Nat.mul_pow _ _ _
    exact ((Nat.pow_le_pow_left hpair dM).trans_eq hmul).trans
      (Nat.mul_pow_le_pow_of_add_le hL hP)
  exact ⟨lift hG, lift hS, hlen, hc, hpairE⟩

/-- Five polynomial pieces, one of them multiplied by `2 ^ e`, fit in `L ^ E · 2 ^ e`. -/
private theorem fiveClock_le {L E0 E e a b c d f : ℕ} (hL : 2 ≤ L) (h5 : 5 + E0 ≤ E)
    (ha : a ≤ L ^ E0) (hb : b ≤ L ^ E0) (hc : c ≤ L ^ E0) (hd : d ≤ L ^ E0)
    (hf : f ≤ L ^ E0) : a + (b + (c + 2 ^ e * d) + f) ≤ L ^ E * 2 ^ e := by
  have hpow : 5 * L ^ E0 ≤ L ^ E := Nat.mul_pow_le_pow_of_add_le hL h5
  have hM : ∀ t, t ≤ L ^ E0 → t ≤ L ^ E0 * 2 ^ e := fun t ht =>
    ht.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos e))
  have hd' : 2 ^ e * d ≤ L ^ E0 * 2 ^ e :=
    (Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_comm _ _)
  calc a + (b + (c + 2 ^ e * d) + f)
      ≤ L ^ E0 * 2 ^ e + (L ^ E0 * 2 ^ e + (L ^ E0 * 2 ^ e + L ^ E0 * 2 ^ e) + L ^ E0 * 2 ^ e) :=
        Nat.add_le_add (hM a ha) (Nat.add_le_add (Nat.add_le_add (hM b hb)
          (Nat.add_le_add (hM c hc) hd')) (hM f hf))
    _ = 5 * L ^ E0 * 2 ^ e := by ring
    _ ≤ L ^ E * 2 ^ e := Nat.mul_le_mul_right _ hpow

/-- The occurrence-machine exponent is at most `C` times the supplied scale. -/
private theorem clauseBranchTime_le {k AC eC dG dS dM E0 E C K : ℕ} {x : ℕ × CNF ℕ}
    {raw : ℕ × CNF ℕ → ℕ} {T : ℕ × CNF ℕ → ℕ} {scale : ℝ}
    (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true) (hraw : raw x = x.2.modelCount)
    (hT : T x = guardLen x ^ dG + clauseTimeExpr AC eC dS dM raw x)
    (hG : encDeg k dG ≤ E0) (hS : encDeg k dS ≤ E0) (h1 : encDeg k 1 ≤ E0)
    (hCe : encDeg k eC ≤ E0) (hP : 5 ^ dM + dM ≤ E0) (h5 : 5 + E0 ≤ E)
    (hquot : ((x.2.vars.length + 1 : ℕ) : ℝ) /
        ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) ≤ ((K : ℕ) : ℝ) * scale)
    (hone : (1 : ℝ) ≤ scale) (hC : AC * (K + 1) ≤ C) :
    (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E *
      (2 : ℝ) ^ ((C : ℝ) * scale) := by
  set L : ℕ := x.1 + x.2.length + 1
  set N := x.2.vars.length
  set s := Nat.sqrt (Nat.log 2 (N + 2))
  set q := (N + 1) / s
  set eNat := AC * (N + 1) / s
  obtain ⟨ha, hb, hc, hd, hf⟩ :=
    clausePieces_le (raw := raw x) (by omega) hv hraw hG hS h1 hCe hP
  have hTnat : T x ≤ L ^ E * 2 ^ eNat := by
    rw [hT, clauseTimeExpr, guardLen]
    exact fiveClock_le (by omega) h5 ha hb hc hd hf
  have hExp : (eNat : ℝ) ≤ (C : ℝ) * scale := by
    have hdiv := mul_div_le_mul_div_add (A := AC) (n := N + 1) (s := s)
    have hqcast : (q : ℝ) ≤ Nat.cast (N + 1) / Nat.cast s := by
      simp only [q]
      exact Nat.cast_div_le
    have hscale : ((K : ℕ) : ℝ) * scale + 1 ≤ ((K + 1 : ℕ) : ℝ) * scale := by
      calc ((K : ℕ) : ℝ) * scale + 1 ≤ ((K : ℕ) : ℝ) * scale + scale := by gcongr
        _ = ((K + 1 : ℕ) : ℝ) * scale := by simp [Nat.cast_add]; ring
    have hcoeff : (AC : ℝ) * (((K + 1 : ℕ) : ℝ) * scale) ≤ (C : ℝ) * scale := by
      calc (AC : ℝ) * (((K + 1 : ℕ) : ℝ) * scale)
          = ((AC * (K + 1) : ℕ) : ℝ) * scale := by simp [Nat.cast_mul]; ring
        _ ≤ (C : ℝ) * scale := mul_le_mul_of_nonneg_right (by exact_mod_cast hC)
          (zero_le_one.trans hone)
    calc (eNat : ℝ) ≤ ((AC * q + AC : ℕ) : ℝ) := by exact_mod_cast hdiv
      _ = (AC : ℝ) * (q : ℝ) + (AC : ℝ) := by simp [Nat.cast_add, Nat.cast_mul]
      _ ≤ (AC : ℝ) * (Nat.cast (N + 1) / Nat.cast s) + (AC : ℝ) := by gcongr
      _ ≤ (AC : ℝ) * (((K : ℕ) : ℝ) * scale) + (AC : ℝ) := by gcongr
      _ = (AC : ℝ) * (((K : ℕ) : ℝ) * scale + 1) := by ring
      _ ≤ (AC : ℝ) * (((K + 1 : ℕ) : ℝ) * scale) := by gcongr
      _ ≤ (C : ℝ) * scale := hcoeff
  have hcast := nat_time_le_rpow hTnat (cast_two_pow_le hExp)
  simpa [L] using hcast

/-- Turn a `2 ^ (C₁₁ · sharp)` bound into `2 ^ (C · scale)` once the exponent has room for `+ 1`. -/
private theorem parityBranchTime_le {k dG E0 E e11 C11 C : ℕ} {x : ℕ × CNF ℕ}
    {T T11 : ℕ × CNF ℕ → ℕ} {sharp scale : ℝ}
    (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true)
    (hT : T x = guardLen x ^ dG + T11 x)
    (hT11 : (T11 x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e11 *
      (2 : ℝ) ^ ((C11 : ℝ) * sharp))
    (hG : encDeg k dG ≤ E0) (hEle : E0 ≤ E) (he11 : e11 ≤ E)
    (hexp : (C11 : ℝ) * sharp + 1 ≤ (C : ℝ) * scale) (hnn : 0 ≤ sharp) :
    (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C : ℝ) * scale) := by
  set L : ℕ := x.1 + x.2.length + 1
  have hguard : ((guardLen x ^ dG : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) ^ E := by
    exact_mod_cast
      ((encPow_le (d := dG) (by omega) hv).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hG)).trans
        (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hEle)
  have h11b : (T11 x : ℝ) ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp) := by
    have hbase : ((L : ℕ) : ℝ) ^ e11 ≤ ((L : ℕ) : ℝ) ^ E :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega)) he11
    calc (T11 x : ℝ) ≤ ((L : ℕ) : ℝ) ^ e11 * (2 : ℝ) ^ ((C11 : ℝ) * sharp) := by
          simpa [L] using hT11
      _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
  set A : ℝ := ((L : ℕ) : ℝ) ^ E
  set s : ℝ := (C11 : ℝ) * sharp
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ s :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hnn)
  have hsum : A + A * (2 : ℝ) ^ s ≤ A * (2 : ℝ) ^ (s + 1) := by
    have hstep : (1 : ℝ) + (2 : ℝ) ^ s ≤ (2 : ℝ) ^ s + (2 : ℝ) ^ s := by linarith
    calc A + A * (2 : ℝ) ^ s = A * (1 + (2 : ℝ) ^ s) := by ring
      _ ≤ A * ((2 : ℝ) ^ s * 2) :=
          mul_le_mul_of_nonneg_left (by rw [mul_comm, two_mul]; exact hstep) (by positivity)
      _ = A * (2 : ℝ) ^ (s + 1) := by
          rw [show (2 : ℝ) ^ s * 2 = (2 : ℝ) ^ (s + 1) from
            (Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) s).symm]
  calc (T x : ℝ) = ((guardLen x ^ dG + T11 x : ℕ) : ℝ) := by rw [hT]
    _ = ((guardLen x ^ dG : ℕ) : ℝ) + (T11 x : ℝ) := by simp [Nat.cast_add]
    _ ≤ A + A * (2 : ℝ) ^ s := add_le_add hguard (by simpa [A, s] using h11b)
    _ ≤ A * (2 : ℝ) ^ (s + 1) := hsum
    _ ≤ A * (2 : ℝ) ^ ((C : ℝ) * scale) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa [s] using hexp))
          (by positivity)

private theorem sharpParityExp {C11 C : ℕ} {sharp : ℝ} (hone : (1 : ℝ) ≤ sharp)
    (hC : C11 + 1 ≤ C) :
    (C11 : ℝ) * sharp + 1 ≤ (C : ℝ) * sharp := by
  calc (C11 : ℝ) * sharp + 1 ≤ (C11 : ℝ) * sharp + sharp := by gcongr
    _ = ((C11 : ℝ) + 1) * sharp := by ring
    _ ≤ (C : ℝ) * sharp :=
        mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add] using (by exact_mod_cast hC))
          (zero_le_one.trans hone)

private theorem boundedParityExp {C11 C' D n : ℕ} (hn : 20 ≤ n)
    (hν : Nat.clog 2 (Nat.clog 2 n) < D) (hC : C11 * (D + 3) + 1 ≤ C') :
    (C11 : ℝ) * sharpCountingExponent n + 1 ≤ (C' : ℝ) * boundedDensityExponent n := by
  set s := sharpCountingExponent n
  set b := boundedDensityExponent n
  have hone : (1 : ℝ) ≤ b := one_le_boundedDensityExponent hn
  have hsharp := sharpCountingExponent_le_mul_boundedDensityExponent (D := D - 1)
    (le_two_pow_of_clog_clog_lt hν)
  have hsum : ((D - 1 : ℕ) : ℝ) + 4 = ((D + 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (D - 1) + 4 = D + 3)
  have hfac : s ≤ ((D + 3 : ℕ) : ℝ) * b := by simpa [hsum] using hsharp
  calc (C11 : ℝ) * s + 1 ≤ (C11 : ℝ) * (((D + 3 : ℕ) : ℝ) * b) + b :=
      add_le_add (mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)) hone
    _ = ((C11 * (D + 3) + 1 : ℕ) : ℝ) * b := by simp [Nat.cast_mul, Nat.cast_add]; ring
    _ ≤ (C' : ℝ) * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hC)
        (boundedDensityExponent_nonneg _)

private theorem branchCount_eq {k : ℕ} {count count11 : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    {raw : ℕ × CNF ℕ → ℕ}
    (hcount : ∀ x, count x =
      if clauseNetworkBranch k x then declaredShift x * raw x else count11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hval11 : ∀ x, count11 x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount) :
    ∀ x, count x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0 := by
  intro x
  by_cases hbr : clauseNetworkBranch k x = true
  · have hv : validDeclaredInput k x.1 x.2 = true := by
      cases hvb : validDeclaredInput k x.1 x.2 with
      | true => rfl
      | false => simp [clauseNetworkBranch, hvb] at hbr
    obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
    have hshift : declaredShift x = 2 ^ (x.1 - x.2.numVars) := rfl
    have hrawEq : raw x = x.2.modelCount := by rw [hraw, hcountC x.2 hw]
    have hon := x.2.modelCountOn_eq_mul_modelCount (Finset.range x.1) hsub
    have hcx : count x = declaredShift x * raw x := by simp [hcount, hbr]
    rw [hcx, hshift, hrawEq, ite_eq_left hv, hon, Finset.card_range]
  · simp [hcount, Bool.eq_false_iff.mpr hbr, hval11]

private theorem sharpClauseQuot {k : ℕ} {x : ℕ × CNF ℕ} (hn : 20 ≤ x.1)
    (hv : validDeclaredInput k x.1 x.2 = true) (hbr : clauseNetworkBranch k x = true) :
    ((x.2.vars.length + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) ≤
      ((128 * (k + 1) : ℕ) : ℝ) * sharpCountingExponent x.1 :=
  occurrences_div_le_sharpCountingExponent (B := k) hn (by
    simpa [Nat.mul_assoc] using (CNF.length_vars_le_mul_length
      (validDeclaredInput_eq_true_iff.mp hv).1).trans
        (Nat.mul_le_mul_left k (by simpa [clauseNetworkBranch, hv] using hbr)))

private theorem boundedClauseQuot {k D : ℕ} {x : ℕ × CNF ℕ} (hn : 20 ≤ x.1)
    (hv : validDeclaredInput k x.1 x.2 = true) (hden : x.2.length ≤ D * x.1) :
    ((x.2.vars.length + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) ≤
      ((128 * (k * D + 1) : ℕ) : ℝ) * boundedDensityExponent x.1 :=
  occurrences_div_le_boundedDensityExponent hn (by
    calc x.2.vars.length ≤ k * x.2.length :=
          CNF.length_vars_le_mul_length (validDeclaredInput_eq_true_iff.mp hv).1
      _ ≤ k * (D * x.1) := Nat.mul_le_mul_left _ hden
      _ = (k * D) * x.1 := by rw [Nat.mul_assoc])

private theorem clog_clog_lt_of_dense {k D : ℕ} {x : ℕ × CNF ℕ}
    (hv : validDeclaredInput k x.1 x.2 = true) (hden : x.2.length ≤ D * x.1)
    (hbr : clauseNetworkBranch k x = false) : Nat.clog 2 (Nat.clog 2 x.1) < D := by
  have hlt : x.1 * Nat.clog 2 (Nat.clog 2 x.1) < x.2.length := by
    by_contra hle
    simp [clauseNetworkBranch, hv, Nat.le_of_not_lt hle] at hbr
  exact Nat.lt_of_mul_lt_mul_left (hlt.trans_le (hden.trans_eq (Nat.mul_comm D x.1)))

/-- The time bound of the combined counter on the inputs selected by `P`, for a scale on which
the occurrence quotient is at most `K` times the scale and the parity arm fits in `C`. -/
private theorem branchTime_le {k AC eC dG dS dM bC E0 E C K C11 e11 a11 b11 : ℕ}
    {T T11 : ℕ × CNF ℕ → ℕ} {raw : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    {scale : ℕ → ℝ} {P : ℕ × CNF ℕ → Prop}
    (hT : ∀ x, T x = guardLen x ^ dG +
      if clauseNetworkBranch k x then clauseTimeExpr AC eC dS dM raw x else T11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount)
    (htime11 : ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
      (T11 x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e11 *
        (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1))
    (hE0 : E0 = room k dG dS eC bC dM e11 a11 b11) (hE : E = E0 + 8)
    (hone : ∀ n, 20 ≤ n → (1 : ℝ) ≤ scale n)
    (hquot : ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true → P x →
      clauseNetworkBranch k x = true →
      ((x.2.vars.length + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) ≤
        ((K : ℕ) : ℝ) * scale x.1)
    (hpar : ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true → P x →
      clauseNetworkBranch k x = false →
      (C11 : ℝ) * sharpCountingExponent x.1 + 1 ≤ (C : ℝ) * scale x.1)
    (hCclause : AC * (K + 1) ≤ C) :
    ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true → P x →
      (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C : ℝ) * scale x.1) := by
  have hroom : E0 = encDeg k 1 + encDeg k dG + encDeg k dS + encDeg k eC + encDeg k bC +
    (5 ^ dM + dM) + e11 + a11 + b11 + 1 := hE0
  have hpow : 0 < 5 ^ dM := by positivity
  have hEle : E0 ≤ E := by omega
  have h5 : 5 + E0 ≤ E := by omega
  intro x hn hv hP
  by_cases hbr : clauseNetworkBranch k x = true
  · obtain ⟨hw, _⟩ := validDeclaredInput_eq_true_iff.mp hv
    exact clauseBranchTime_le hn hv ((hraw x).trans (hcountC x.2 hw))
      (show T x = guardLen x ^ dG + clauseTimeExpr AC eC dS dM raw x from by simp [hT, hbr])
      (by omega) (by omega) (by omega) (by omega) (by omega) h5
      (hquot x hn hv hP hbr) (hone _ hn) hCclause
  · exact parityBranchTime_le hn hv
      (show T x = guardLen x ^ dG + T11 x from by simp [hT, hbr]) (htime11 x hn hv)
      (by omega) hEle (by omega) (hpar x hn hv hP (Bool.eq_false_iff.mpr hbr))
      (sharpCountingExponent_nonneg _)

private theorem paritySpace_le {k dG E0 E a11 b11 : ℕ} {x : ℕ × CNF ℕ} {S11 : ℕ × CNF ℕ → ℕ}
    (hL : 2 ≤ x.1 + x.2.length + 1) (hv : validDeclaredInput k x.1 x.2 = true)
    (hS : S11 x ≤ a11 * (x.1 + x.2.length + 1) ^ b11) (hG : encDeg k dG ≤ E0)
    (hab : a11 + b11 ≤ E0) (h2 : 2 + E0 ≤ E) :
    guardLen x ^ dG + S11 x ≤ (x.1 + x.2.length + 1) ^ E := by
  set L : ℕ := x.1 + x.2.length + 1
  have hpos : 0 < L := by omega
  have htwoL : 2 ≤ L := by simpa [L] using hL
  have hguard :=
    (encPow_le (d := dG) htwoL hv).trans (Nat.pow_le_pow_right hpos hG)
  have h11 : S11 x ≤ L ^ E0 := by
    have hSL : S11 x ≤ a11 * L ^ b11 := by simpa [L] using hS
    exact (hSL.trans (Nat.mul_pow_le_pow_of_add_le htwoL le_rfl)).trans
      (Nat.pow_le_pow_right hpos hab)
  exact (Nat.add_le_add hguard h11).trans (by
    rw [show L ^ E0 + L ^ E0 = 2 * L ^ E0 by ring]
    exact Nat.mul_pow_le_pow_of_add_le htwoL h2)

private theorem branchSpace_le {k dG dS eC dM bC E0 E e11 a11 b11 : ℕ}
    {S S11 : ℕ × CNF ℕ → ℕ} {raw : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    (hS : ∀ x, S x = guardLen x ^ dG +
      if clauseNetworkBranch k x then clauseSpaceExpr dS bC dM raw x else S11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount)
    (hspace11 : ∀ x, validDeclaredInput k x.1 x.2 = true →
      S11 x ≤ a11 * (x.1 + x.2.length + 1) ^ b11)
    (hE0 : E0 = room k dG dS eC bC dM e11 a11 b11) (hE : E = E0 + 8) :
    ∀ x, validDeclaredInput k x.1 x.2 = true → 2 ≤ x.1 + x.2.length + 1 →
      S x ≤ (x.1 + x.2.length + 1) ^ E := by
  have hroom : E0 = encDeg k 1 + encDeg k dG + encDeg k dS + encDeg k eC + encDeg k bC +
    (5 ^ dM + dM) + e11 + a11 + b11 + 1 := hE0
  have hpow : 0 < 5 ^ dM := by positivity
  have h2 : 2 + E0 ≤ E := by omega
  intro x hv hL
  by_cases hbr : clauseNetworkBranch k x = true
  · obtain ⟨hw, _⟩ := validDeclaredInput_eq_true_iff.mp hv
    obtain ⟨ha, hb, hc, hd, hf⟩ := clausePieces_le (n := x.1) (φ := x.2) (raw := raw x)
      (dC := bC) (dG := dG) (dS := dS) (dM := dM) (E0 := E0) hL hv
      ((hraw x).trans (hcountC x.2 hw)) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show S x = guardLen x ^ dG + clauseSpaceExpr dS bC dM raw x from by simp [hS, hbr]]
    simpa [clauseSpaceExpr, Nat.pow_zero, Nat.one_mul, Nat.mul_one] using
      fiveClock_le (e := 0) hL (by omega) ha hb hc hd hf
  · rw [show S x = guardLen x ^ dG + S11 x from by simp [hS, hbr]]
    exact paritySpace_le (E0 := E0) hL hv (hspace11 x hv) (by omega) (by omega) h2

private theorem eq_zero_nil_of_length_eq_one {x : ℕ × CNF ℕ} (h : x.1 + x.2.length + 1 = 1) :
    x = (0, []) := by
  obtain ⟨n, φ⟩ := x
  have h' : n + φ.length + 1 = 1 := h
  simp [List.eq_nil_of_length_eq_zero (by omega : φ.length = 0), (by omega : n = 0)]

/-- **Theorem 1.1, both densities.** The declared count `n` is encoded in unary (`encUnary`).
One machine returns `modelCountOn (Finset.range n)` on a
valid declared `k`-CNF and `0` otherwise. For `n ≥ 20` its time is
`(n + m) ^ O_k(1) · 2 ^ O_k(sharpCountingExponent n)` and its space is `(n + m) ^ O_k(1)`.
For each `D`, on `m ≤ D n` the same time is
`(n + m) ^ O_k(1) · 2 ^ O_{k,D}(boundedDensityExponent n)`. The degree does not depend on `D`. -/
theorem exists_theorem11Counter_boundedDensity (k : ℕ) :
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        x.2.modelCountOn (Finset.range x.1) else 0) ∧
      (∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1)) ∧
      (∀ D : ℕ, ∃ C' : ℕ, ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        x.2.length ≤ D * x.1 →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C' : ℝ) * boundedDensityExponent x.1)) ∧
      (∀ x, validDeclaredInput k x.1 x.2 = true →
        S x ≤ a * (x.1 + x.2.length + 1) ^ b) := by
  obtain ⟨count11, T11, S11, C11, e11, a11, b11, h11, hval11, htime11, hspace11⟩ :=
    ArbitraryDensityCounter.exists_arbitraryDensityCounter k
  obtain ⟨countC, AC, eC, bC, hcountC, hC⟩ := exists_modelCounter_occurrences k
  obtain ⟨dG, _, hG⟩ := (computableInPolyTime_clauseNetworkBranch k).exists_degree
  obtain ⟨dS, _, hS⟩ := computableInPolyTime_declaredShift.exists_degree
  obtain ⟨dM, _, hM⟩ := binary_mul.exists_degree
  let encIn := encProd encUnary encCNF
  let raw (x : ℕ × CNF ℕ) : ℕ := countC x.2
  have hraw : ComputableInOWithOutput raw encIn encNat
      (fun x => (encIn x).length +
        2 ^ (AC * (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) *
          ((encCNF x.2).length + 1) ^ eC)
      (fun x => (encIn x).length + ((encCNF x.2).length + 1) ^ bC) :=
    hC.comp (ComputableInOWithOutput.snd encUnary encCNF)
  let clause (x : ℕ × CNF ℕ) : ℕ := declaredShift x * raw x
  have hpair := hS.inO.prod hraw
  have hclause : ComputableInOWithOutput clause encIn encNat
      (fun x => clauseTimeExpr AC eC dS dM raw x)
      (fun x => clauseSpaceExpr dS bC dM raw x) := by
    simpa only [clause, clauseTimeExpr, clauseSpaceExpr, guardLen, encIn,
      Function.comp_def] using hM.inO.comp hpair
  let count (x : ℕ × CNF ℕ) : ℕ :=
    if clauseNetworkBranch k x then clause x else count11 x
  let T (x : ℕ × CNF ℕ) : ℕ :=
    guardLen x ^ dG + if clauseNetworkBranch k x then clauseTimeExpr AC eC dS dM raw x else T11 x
  let S (x : ℕ × CNF ℕ) : ℕ :=
    guardLen x ^ dG + if clauseNetworkBranch k x then clauseSpaceExpr dS bC dM raw x else S11 x
  have hcomp : ComputableInOWithOutput count encIn encNat T S := by
    simpa only [count, T, S, guardLen, clauseTimeExpr, clauseSpaceExpr, encIn,
      Function.comp_def] using (hG.inO).ite hclause h11
  let E0 : ℕ := room k dG dS eC bC dM e11 a11 b11
  let E : ℕ := E0 + 8
  let C : ℕ := max (AC * (128 * (k + 1) + 1)) (C11 + 1)
  let aS := S (0, [])
  have haS : 1 ≤ aS :=
    (Nat.one_le_pow dG _ (by simp [guardLen] : 1 ≤ guardLen (0, []))).trans (Nat.le_add_right _ _)
  refine ⟨count, T, S, C, E, aS, E, hcomp,
    branchCount_eq (fun _ => rfl) (fun _ => rfl) hval11 hcountC,
    fun x hn hv => branchTime_le (P := fun _ => True) (K := 128 * (k + 1))
      (scale := sharpCountingExponent) (fun _ => rfl) (fun _ => rfl) hcountC htime11 rfl rfl
      (fun _ hn => one_le_sharpCountingExponent (by omega))
      (fun _ hn hv _ hbr => sharpClauseQuot hn hv hbr)
      (fun _ hn _ _ _ => sharpParityExp (one_le_sharpCountingExponent (by omega))
        (le_max_right _ _ : C11 + 1 ≤ C))
      (le_max_left _ _) x hn hv trivial,
    fun D => ⟨max (AC * (128 * (k * D + 1) + 1)) (C11 * (D + 3) + 1), fun x hn hv hden =>
      branchTime_le (P := fun x => x.2.length ≤ D * x.1) (K := 128 * (k * D + 1))
        (scale := boundedDensityExponent) (fun _ => rfl) (fun _ => rfl) hcountC htime11 rfl rfl
        (fun _ hn => one_le_boundedDensityExponent hn)
        (fun _ hn hv hden _ => boundedClauseQuot hn hv hden)
        (fun _ hn hv hden hbr => boundedParityExp hn (clog_clog_lt_of_dense hv hden hbr)
          (le_max_right _ _)) (le_max_left _ _) x hn hv hden⟩,
    fun x hv => by
      set L := x.1 + x.2.length + 1
      by_cases h1 : L = 1
      · simp [eq_zero_nil_of_length_eq_one h1, h1, aS]
      · have h2 : 2 ≤ L := by omega
        exact (branchSpace_le (fun _ => rfl) (fun _ => rfl) hcountC hspace11 rfl rfl x hv h2).trans
          (le_mul_of_one_le_left (Nat.zero_le _) haS)⟩

/-- Concrete counts, and the `D = 1` time bound on a one-clause formula. The
`ComputableInOWithOutput`
conjunct is the machine. `n` is the unary declared count. -/
private example :
    ∃ count T S, ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      count (20, []) = 2 ^ 20 ∧ count (20, [[]]) = 0 ∧
        count (20, [[(20, true)]]) = 0 ∧
        ∃ e C', (T (20, [[(0, true)]]) : ℝ) ≤ ((20 + 1 + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C' : ℝ) * ((20 : ℝ) / Real.sqrt (Real.log (20 : ℝ)))) := by
  obtain ⟨count, T, S, _, e, _, _, hcomp, hcount, _, hdense, _⟩ :=
    exists_theorem11Counter_boundedDensity 2
  obtain ⟨C', hC'⟩ := hdense 1
  refine ⟨count, T, S, hcomp, ?_, ?_, ?_, e, C', ?_⟩
  · have hv : validDeclaredInput 2 20 ([] : CNF ℕ) = true := by decide
    rw [hcount (20, [])]
    simp [hv, modelCountOn_nil, Finset.card_range]
  · have hv : validDeclaredInput 2 20 ([[]] : CNF ℕ) = true := by decide
    rw [hcount (20, [[]])]
    simp [hv, modelCountOn_eq_zero_of_nil_mem (by simp : [] ∈ ([[]] : CNF ℕ))]
  · have hv : validDeclaredInput 2 20 ([[(20, true)]] : CNF ℕ) = false := by decide
    rw [hcount (20, [[(20, true)]])]
    simp [hv]
  · have hv : validDeclaredInput 2 20 ([[(0, true)]] : CNF ℕ) = true := by decide
    have hm : ([[(0, true)]] : CNF ℕ).length ≤ 1 * 20 := by decide
    have hden := hC' (20, [[(0, true)]]) (by decide) hv hm
    have hcmp := (div_sqrt_log_le_two_mul_boundedDensityExponent (by decide : 20 ≤ 20)).1
    have hexp : (C' : ℝ) * boundedDensityExponent 20 ≤
        (C' : ℝ) * ((20 : ℝ) / Real.sqrt (Real.log (20 : ℝ))) :=
      mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg _)
    exact hden.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity))

end Cslib.Complexity.Theorem11BoundedDensity

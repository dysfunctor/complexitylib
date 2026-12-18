/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineExpUniversalSim
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonalBounds
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonalVerifier
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimeCutoff
import CslibFrontier.Computability.Complexity.Classes.Time.BoundedExists
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen

/-!
# A fine nondeterministic exponential time hierarchy by lazy diagonalization

The coarse exponential hierarchy (`Cslib.Complexity.NTIME_two_pow_ssubset_NTIME_two_pow_of_le`)
has an `8 k + 16` gap in the exponent because it runs the quadratic universal simulator. Replacing
the simulator with the `O(t log t)` windowed universal machine
(`Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`), choosing certificates of length
`certLen e m = 2 ^ (m - e * Nat.size (m + 1))` (computed in unary in `O(2 ^ n)` time via
`ComputableInOWithOutput.unary_two_pow`), and testing the horizon `horizon c P = 2 ^ (P + c)`
without
writing it in unary (`Nat.size m ≤ 2 ^ r ↔ Nat.size (Nat.size m - 1) ≤ r`) narrows the gap to a
fixed polynomial factor:

* `Cslib.Complexity.exists_NTIME_two_pow_div_pow_ssubset`: there is an explicit constant `k` such
  that `NTIME (2 ^ n / (n + 1) ^ k) ⊂ NTIME (2 ^ n)` on bit strings, separated by the explicit
  lazy diagonal `Cslib.Complexity.fineExpLazyDiagonal`.
* `Cslib.Complexity.NTIME_two_pow_sub_rpow_ssubset`: for every real `δ > 0` and `c₀ > 0`,
  `NTIME (⌊2 ^ (n - c₀ * n ^ δ)⌋₊) ⊂ NTIME (2 ^ n)` on bit strings.

This is the fine exponential form of the nondeterministic time hierarchy theorem needed by
Williams's `ACC⁰` lower-bound program ([Zak1983]; [Williams2014], Section 3, p. 8). The
polynomial-factor exponent `k` reflects the fixed polynomial overhead of description decoding and
the windowed universal simulator, rather than the sharper `o(2 ^ n / n)` gap of a direct
RAM simulation.

## Main definitions

* `Cslib.Complexity.FineExpLazyDiagonal.horizon`: interval horizon of the fine exponential lazy
  diagonal (the certificate length `Cslib.Complexity.FineExpLazyDiagonal.certLen` and step budget
  `Cslib.Complexity.FineExpLazyDiagonal.budget` live in `FineExpUniversalSim`).
* `Cslib.Complexity.fineExpLazyDiagonal`: the explicit separating language.

## Main results

* `Cslib.Complexity.exists_length_ge_fineExpLazyDiagonal_disagree`: every problem in
  `NTIME (2 ^ n / (n + 1) ^ (e + 1))` differs from `fineExpLazyDiagonal e c` at arbitrarily large
  lengths; `Cslib.Complexity.fineExpLazyDiagonal_notMem_NTIME`: so the diagonal is outside it.
* `Cslib.Complexity.exists_fineExpLazyDiagonal_mem_NTIME`: for all sufficiently large `e` and
  `c` (depending on `e`), `fineExpLazyDiagonal e c ∈ NTIME (2 ^ n)`.
* `Cslib.Complexity.exists_NTIME_two_pow_div_pow_ssubset`:
  `∃ k, NTIME (2 ^ n / (n + 1) ^ k) ⊂ NTIME (2 ^ n)`.
* `Cslib.Complexity.NTIME_two_pow_sub_rpow_ssubset`:
  `NTIME (⌊2 ^ (n - c₀ * n ^ δ)⌋₊) ⊂ NTIME (2 ^ n)` for all `δ > 0` and `c₀ > 0`.
* `Cslib.Complexity.exists_mem_NTIME_two_pow_forall_exists_length_ge`: the same separation at
  arbitrarily large lengths, robust under changes on finitely many lengths.
* `Cslib.Complexity.eventually_floor_two_pow_sub_rpow_le`: subexponential savings eventually beat
  every polynomial factor.

## References

* [S. Žák, *A Turing machine time hierarchy*][Zak1983]
* [R. Williams, *Non-uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Section 3,
  p. 8][Williams2014]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter

namespace FineExpLazyDiagonal

/-- Horizon of the interval starting at length `P`: `2 ^ (P + c)`. -/
@[expose] def horizon (c P : ℕ) : ℕ :=
  2 ^ (P + c)

end FineExpLazyDiagonal

open FineExpLazyDiagonal

/-- **The fine exponential lazy diagonal language** with parameters `e` and `c`: the words `x`
with an accepted certificate of length `2 ^ ((x.length + 1) - e * Nat.size (x.length + 2))`. -/
@[expose] def fineExpLazyDiagonal (e c : ℕ) : Set (List Bool) :=
  Diagonal.lazyLanguage (budget e) (certLen e) (horizon c)

/-! ### Lower bound: outside `NTIME (2 ^ n / (n + 1) ^ (e + 1))` -/

private theorem exists_le_fineCertLen (e c₀ : ℕ) :
    ∃ M, ∀ m, M ≤ m → c₀ * (2 ^ m / (m + 1) ^ (e + 1)) + c₀ ≤ certLen e m := by
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow
      (f := fun m => 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e) (by fun_prop))
  refine ⟨max M₁ (2 * (c₀ + 1) * 2 ^ e), fun m hm => ?_⟩
  have hm₁ : M₁ ≤ m := (le_max_left _ _).trans hm
  have hm₂ : 2 * (c₀ + 1) * 2 ^ e ≤ m := (le_max_right _ _).trans hm
  have hbig : 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e < 2 ^ m := hM₁ m hm₁
  have hpow_sz : 2 ^ (e * Nat.size (m + 1)) ≤ 2 ^ e * (m + 1) ^ e := by
    rw [mul_comm e, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by nat_log) e
  have hsub : e * Nat.size (m + 1) ≤ m := by
    have h1 : 1 ≤ 2 * (c₀ + 1) := by omega
    have h2 : 2 ^ e * (m + 1) ^ e ≤ 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e := by
      rw [mul_assoc (2 * (c₀ + 1))]
      exact Nat.le_mul_of_pos_left _ h1
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 (lt_of_le_of_lt (hpow_sz.trans h2) hbig)).le
  have hdiv : 2 ^ m / (m + 1) ^ (e + 1) * (m + 1) ^ (e + 1) ≤ 2 ^ m :=
    Nat.div_mul_le_self _ _
  have hterm1 : 2 * (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) * (2 ^ e * (m + 1) ^ e)) ≤ 2 ^ m := by
    have hcoeff : 2 * c₀ * 2 ^ e ≤ m + 1 := by
      have : 2 * c₀ * 2 ^ e ≤ 2 * (c₀ + 1) * 2 ^ e :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    calc 2 * (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) * (2 ^ e * (m + 1) ^ e))
        = (2 * c₀ * 2 ^ e) * ((2 ^ m / (m + 1) ^ (e + 1)) * (m + 1) ^ e) := by ring
      _ ≤ (m + 1) * ((2 ^ m / (m + 1) ^ (e + 1)) * (m + 1) ^ e) :=
          Nat.mul_le_mul_right _ hcoeff
      _ = 2 ^ m / (m + 1) ^ (e + 1) * (m + 1) ^ (e + 1) := by
          rw [pow_succ]; ring
      _ ≤ 2 ^ m := hdiv
  have hterm2 : 2 * (c₀ * (2 ^ e * (m + 1) ^ e)) ≤ 2 ^ m := by
    have hle : 2 * (c₀ * (2 ^ e * (m + 1) ^ e)) ≤ 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e := by
      have : 2 * c₀ ≤ 2 * (c₀ + 1) := by omega
      calc 2 * (c₀ * (2 ^ e * (m + 1) ^ e)) = (2 * c₀) * (2 ^ e * (m + 1) ^ e) := by ring
        _ ≤ (2 * (c₀ + 1)) * (2 ^ e * (m + 1) ^ e) := Nat.mul_le_mul_right _ this
        _ = 2 * (c₀ + 1) * 2 ^ e * (m + 1) ^ e := by ring
    exact hle.trans hbig.le
  have hsum : (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) + c₀) * (2 ^ e * (m + 1) ^ e) ≤ 2 ^ m := by
    have : 2 * ((c₀ * (2 ^ m / (m + 1) ^ (e + 1)) + c₀) * (2 ^ e * (m + 1) ^ e)) =
        2 * (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) * (2 ^ e * (m + 1) ^ e)) +
          2 * (c₀ * (2 ^ e * (m + 1) ^ e)) := by ring
    omega
  have hmul : (c₀ * (2 ^ m / (m + 1) ^ (e + 1)) + c₀) * 2 ^ (e * Nat.size (m + 1)) ≤
      certLen e m * 2 ^ (e * Nat.size (m + 1)) := by
    rw [certLen, ← pow_add, Nat.sub_add_cancel hsub]
    exact (Nat.mul_le_mul_left _ hpow_sz).trans hsum
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)

/-- **Every problem in `NTIME (2 ^ n / (n + 1) ^ (e + 1))` differs from the fine exponential lazy
diagonal at arbitrarily large lengths**
(`Cslib.Complexity.Diagonal.exists_length_ge_lazyLanguage_disagree`). -/
theorem exists_length_ge_fineExpLazyDiagonal_disagree (e c : ℕ) {B : Set (List Bool)}
    (hB : B ∈ NTIME encBits fun n => 2 ^ n / (n + 1) ^ (e + 1)) (N₀ : ℕ) :
    ∃ y : List Bool, N₀ ≤ y.length ∧ ¬ (y ∈ fineExpLazyDiagonal e c ↔ y ∈ B) :=
  Diagonal.exists_length_ge_lazyLanguage_disagree (exists_le_fineCertLen e)
    (fun c₂ => ⟨2 ^ c₂, fun y v hy hv => by
      have hsz : c₂ < Nat.size (y.length + 1) := Nat.lt_size.mpr (by omega)
      have hlen : (encProd encBits encBits (y, v)).length + 1 =
          2 * y.length + 2 + certLen e y.length := by
        enc_len [hv]
      rw [hlen, budget, mul_comm c₂]
      exact Nat.mul_le_mul_left _ (by omega)⟩)
    (fun P => by
      have h1 : P + 1 ≤ 2 ^ (P + c) := by nat_log
      exact h1.trans_lt Nat.lt_two_pow_self) hB N₀

/-- **The fine exponential lazy diagonal is outside `NTIME (2 ^ n / (n + 1) ^ (e + 1))`**
(`Cslib.Complexity.Diagonal.lazyLanguage_notMem_NTIME`). -/
theorem fineExpLazyDiagonal_notMem_NTIME (e c : ℕ) :
    fineExpLazyDiagonal e c ∉ NTIME encBits fun n => 2 ^ n / (n + 1) ^ (e + 1) := fun hD =>
  let ⟨_, _, hy⟩ := exists_length_ge_fineExpLazyDiagonal_disagree e c hD 0
  hy Iff.rfl

/-! ### Upper bound: inside `NTIME (2 ^ n)` via the `O(t log t)` universal machine -/

private theorem size_le_two_pow_iff (m r : ℕ) :
    Nat.size m ≤ 2 ^ r ↔ Nat.size (Nat.size m - 1) ≤ r := by
  conv_rhs => rw [Nat.size_le]
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  omega

/-- Horizon comparison `Nat.size (|x| + shift) ≤ 2 ^ (2 * |undelimit x| + 1 + c)` is polynomial-time
in `x` alone, without ever materializing the exponential horizon in unary. -/
private theorem computableInPolyTime_horizonTest (c shift : ℕ) :
    ComputableInPolyTime (fun x : List Bool =>
      decide (Nat.size (x.length + shift) ≤ horizon c (2 * (undelimit x).length + 1)))
      encBits encBool := by
  have hs1 : ComputableInPolyTime (fun x : List Bool => Nat.size (x.length + shift))
      encBits encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hs2 : ComputableInPolyTime (fun x : List Bool => Nat.size (Nat.size (x.length + shift) - 1))
      encBits encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hr : ComputableInPolyTime (fun x : List Bool => 2 * (undelimit x).length + 1 + c)
      encBits encUnary := by fun_prop
  exact (ComputableInPolyTime.unary_le.comp (hs2.prod hr)).of_enc_eq fun x => by
    simp only [horizon, Function.comp_apply, encBool_apply, List.cons.injEq, and_true]
    exact decide_eq_decide.mpr
      (size_le_two_pow_iff (x.length + shift) (2 * (undelimit x).length + 1 + c))

attribute [local irreducible] ComputableInOWithOutput in
/-- **Fast `lazyAccepts` simulation** via the `O(t log t)` windowed universal machine: on input
`(code, y, v)`, the simulation runs in time `O(|enc| + (|code| + 1)^dd + (|y| + 1)^db +
((|code| + 1)^ed + 1)^6 * (budget e y v + 1) * (log₂ (budget e y v + 1) + 1))`, with no quadratic
dependence on `|v|`. -/
private theorem exists_computableInO_fineAccepts :
    ∃ (dd ed : ℕ), ∀ e : ℕ, ∃ (db : ℕ),
      ComputableInOWithOutput
        (fun q : List Bool × List Bool × List Bool =>
          Diagonal.lazyAccepts (budget e) q.1 q.2.1 q.2.2)
        Diagonal.encLazyAcceptsInput encBool
        (fun q => (Diagonal.encLazyAcceptsInput q).length + (q.1.length + 1) ^ dd +
          (q.2.1.length + 1) ^ db +
          ((q.1.length + 1) ^ ed + 1) ^ 6 *
            ((budget e q.2.1 q.2.2 + 1) * (Nat.log 2 (budget e q.2.1 q.2.2 + 1) + 1)))
        (fun q => (Diagonal.encLazyAcceptsInput q).length + (q.1.length + 1) ^ dd +
          (q.2.1.length + 1) ^ db +
          ((q.1.length + 1) ^ ed + 1) ^ 6 *
            ((budget e q.2.1 q.2.2 + 1) * (Nat.log 2 (budget e q.2.1 q.2.2 + 1) + 1))) := by
  obtain ⟨dd, ed, hwin⟩ := exists_computableInO_windowedLazyAccepts
  refine ⟨dd, ed, fun e => ?_⟩
  obtain ⟨db, hacc⟩ := hwin e
  have hfst := ComputableInOWithOutput.fst encBits (encProd encBits encBits)
  have hsnd := ComputableInOWithOutput.snd encBits (encProd encBits encBits)
  have hmap :=
    (hfst.prod ((ComputableInOWithOutput.fst encBits encBits).comp_linear hsnd)).prod hsnd
  refine ⟨db, ((hacc.comp hmap).mono 6 (fun q => ?_) (fun q => ?_)).of_enc_eq fun _ => rfl⟩
  all_goals
    have hlen : (encWindowedInput ((q.1, q.2.1), q.2)).length ≤
        2 * (Diagonal.encLazyAcceptsInput q).length := by
      change (encWindowedInput ((q.1, q.2.1), (q.2.1, q.2.2))).length ≤ _
      enc_len [encWindowedInput, Diagonal.encLazyAcceptsInput]
    dsimp only [Function.comp_apply, budget, Diagonal.encLazyAcceptsInput] at *
    omega

/-- Capped step budget polynomial in `((code, y), u)` (and equal to `budget e y _` when
`u = certLen e |y|`). -/
private def capBudget (e : ℕ) (p : ((List Bool × List Bool) × ℕ) × List Bool) : ℕ :=
  min (budget e p.1.1.2 [])
    ((2 * p.1.1.2.length + 2 + p.1.2) * (Nat.size (p.1.1.2.length + 1) + 1))

/-- Capped acceptance test for brute-force search at the end of an interval. -/
private def capTest (e : ℕ) (p : ((List Bool × List Bool) × ℕ) × List Bool) : Bool :=
  !Diagonal.verdict
    (universal (decodeDesc p.1.1.1, (delimit p.1.1.2 ++ p.2).map eBit, capBudget e p))

private theorem computableInPolyTime_capBudget (e : ℕ) :
    ComputableInPolyTime (capBudget e)
      (encProd (encProd (encProd encBits encBits) encUnary) encBits) encNat := by
  set encB := encProd (encProd encBits encBits) encUnary
  have hy : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool => p.1.1.2)
      (encProd encB encBits) encBits := by fun_prop
  have hu : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool => p.1.2)
      (encProd encB encBits) encUnary := by fun_prop
  have hb1 : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
      budget e p.1.1.2 []) (encProd encB encBits) encNat :=
    (computableInPolyTime_budgetOfY e).comp hy
  have hsz0 : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
      Nat.size (p.1.1.2.length + 1)) (encProd encB encBits) encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  have hb2 : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
      (2 * p.1.1.2.length + 2 + p.1.2) * (Nat.size (p.1.1.2.length + 1) + 1))
      (encProd encB encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hle := ComputableInPolyTime.binary_le' hb1 hb2
  exact (hle.ite hb1 hb2).of_enc_eq fun p => by
    dsimp only [capBudget]
    split_ifs with h
    · rw [Nat.min_eq_left (of_decide_eq_true h)]
    · rw [Nat.min_eq_right (Nat.le_of_not_le (of_decide_eq_false (Bool.eq_false_iff.2 h)))]

attribute [local irreducible] ComputableInOWithOutput Universal.decodeDesc Universal.eDesc in
private theorem computableInPolyTime_capTest (e : ℕ) :
    ComputableInPolyTime (capTest e)
      (encProd (encProd (encProd encBits encBits) encUnary) encBits) encBool := by
  set encQ := encProd encBits encBits
  set encB := encProd encQ encUnary
  obtain ⟨_, _, hdec⟩ := exists_computableInDegree_decodeDesc
  have hdesc : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
      decodeDesc p.1.1.1) (encProd encB encBits) eDesc :=
    hdec.computableInPolyTime.comp (by fun_prop)
  have hword : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
      delimit p.1.1.2 ++ p.2) (encProd encB encBits) encBits := by
    have h1 : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
        (p.1.1.2, p.2)) (encProd encB encBits) (encProd encBits encBits) := by fun_prop
    exact h1.of_enc_eq fun _ => rfl
  have hsym : ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
      (delimit p.1.1.2 ++ p.2).map eBit) (encProd encB encBits) (encList encUnary) :=
    (Universal.computableInO_map_eBit.computableInPolyTime
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)).comp hword
  have hpre := hdesc.prod (hsym.prod (computableInPolyTime_capBudget e))
  obtain ⟨Tp, Sp, hTp, hSp, hpreO⟩ := hpre.exists_computableInO
  have hU := computableInO_universal_polynomialBound.comp hpreO
  obtain ⟨_, dI, hcI⟩ := hpre.exists_degree
  obtain ⟨cL, hlen⟩ := hcI.2
  have hIpoly : PolyBounded (fun p => (encProd encB encBits p).length)
      (fun p => (eIn (decodeDesc p.1.1.1, (delimit p.1.1.2 ++ p.2).map eBit,
        capBudget e p)).length + 1) :=
    PolyBounded.of_forall_le (cL + 1) dI fun p => by
      have h := hlen p
      have h1 : 1 ≤ ((encProd encB encBits p).length + 1) ^ dI :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [eIn] at h ⊢
      have : (cL + 1) * ((encProd encB encBits p).length + 1) ^ dI =
          cL * ((encProd encB encBits p).length + 1) ^ dI +
            ((encProd encB encBits p).length + 1) ^ dI := by ring
      omega
  have hBpoly : PolyBounded (fun p => (encProd encB encBits p).length)
      (fun p => capBudget e p + 1) :=
    PolyBounded.of_forall_le 12 2 fun p => by
      have hy : p.1.1.2.length ≤ (encProd encB encBits p).length := by enc_len [encB, encQ]
      have hu : p.1.2 ≤ (encProd encB encBits p).length := by enc_len [encB, encQ]
      have hsz : Nat.size (p.1.1.2.length + 1) ≤ p.1.1.2.length + 1 :=
        Nat.size_le.2 Nat.lt_two_pow_self
      set n := (encProd encB encBits p).length
      have h1 : capBudget e p ≤ (3 * (n + 1)) * (2 * (n + 1)) :=
        (Nat.min_le_right _ _).trans (Nat.mul_le_mul (by omega) (by omega))
      have h2 : (3 * (n + 1)) * (2 * (n + 1)) = 6 * (n + 1) ^ 2 := by ring
      have h3 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      omega
  have hU_poly : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × ℕ) × List Bool =>
        universal (decodeDesc p.1.1.1, (delimit p.1.1.2 ++ p.2).map eBit, capBudget e p))
      (encProd encB encBits) eOut :=
    hU.computableInPolyTime
      (hTp.add ((hIpoly.pow 4).mul (hBpoly.pow 2)))
      (hSp.add ((hIpoly.pow 2).mul hBpoly))
  have hv_poly : ComputableInPolyTime Diagonal.verdict eOut encBool :=
    Diagonal.computableInO_verdict_linear.computableInPolyTime
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
  have hnot_poly : ComputableInPolyTime (fun b : Bool => !b) encBool encBool :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
      fun b : Bool => !b).computableInPolyTime
  exact hnot_poly.comp (hv_poly.comp hU_poly)

attribute [local irreducible] ComputableInOWithOutput Universal.decodeDesc Universal.eDesc in
/-- Exhaustive search at the end of an interval runs in time
`2 ^ (K * (|enc q| + certLen e |q.2|))`, using `capTest e` so the search predicate is
polynomial-time in the supplied unary certificate length `u` (and agrees with `budget e` when
`u = certLen e |q.2|`). -/
private theorem exists_computableInO_fineBrute (e : ℕ) :
    ∃ K, ComputableInOWithOutput
      (fun q : List Bool × List Bool =>
        (Cslib.BitString.enumList (certLen e q.2.length)).any
          (Diagonal.lazyAccepts (budget e) q.1 q.2))
      (encProd encBits encBits) encBool
      (fun q => 2 ^ (K * ((encProd encBits encBits q).length + certLen e q.2.length)))
      (fun q => 2 ^ (K * ((encProd encBits encBits q).length + certLen e q.2.length))) := by
  set encQ := encProd encBits encBits with hencQ
  set encB := encProd encQ encUnary with hencB
  obtain ⟨Tf, Sf, hTf, hSf, hf⟩ := (computableInPolyTime_capTest e).exists_computableInO
  obtain ⟨K₀, hsearch⟩ := exists_computableInO_any_enumList hf hTf hSf
    (ComputableInPolyTime.snd encQ encUnary)
  have hExp0 : ComputableInPolyTime (fun y : List Bool => y.length - e * Nat.size (y.length + 1))
      encBits encUnary := by
    simpa only [Nat.add_zero] using computableInPolyTime_certExp e 0
  have hExp : ComputableInPolyTime (fun q : List Bool × List Bool =>
      q.2.length - e * Nat.size (q.2.length + 1)) encQ encUnary :=
    hExp0.comp (ComputableInPolyTime.snd encBits encBits)
  obtain ⟨C, hcl⟩ := hExp.exists_computableInO_unary_two_pow
  have hpair :=
    (ComputableInOWithOutput.of_eq (f := fun q : List Bool × List Bool => q) (encIn := encQ)
    (encMid := encQ) fun _ => rfl).prod hcl
  have h := hsearch.comp hpair
  refine ⟨3 * K₀ + 4, (h.mono (C + 3) (fun q => ?_) (fun q => ?_)).of_enc_eq fun q => ?_⟩
  rotate_left 2
  · simp only [Function.comp_apply, encBool_apply, List.cons.injEq, and_true]
    congr 1
    funext v
    change Diagonal.lazyAccepts (budget e) q.1 q.2 v = capTest e ((q, certLen e q.2.length), v)
    simp only [capTest, capBudget, Diagonal.lazyAccepts, budget, min_self]
  all_goals
    set N := (encQ q).length
    set c := certLen e q.2.length
    have hc1 : 1 ≤ c := Nat.one_le_two_pow
    have he1 : (encProd encQ encUnary (q, c)).length = 2 * N + 1 + c := by
      rw [length_encProd, encUnary_apply, List.length_replicate]
    have h4 : (4 : ℕ) ^ (q.2.length - e * Nat.size (q.2.length + 1)) = c * c := by
      rw [show c = 2 ^ (q.2.length - e * Nat.size (q.2.length + 1)) from rfl, ← mul_pow]
      norm_num
    have hbound := LazyDiagonal.brute_bound_aux C K₀ N c hc1
    have hcc1 : c ≤ c * c := Nat.le_mul_of_pos_left c hc1
    dsimp only [Function.comp_apply] at *
    rw [show 2 ^ (q.2.length - e * Nat.size (q.2.length + 1)) = c from rfl, he1]
    try rw [h4]
    omega

/-- **The fine exponential lazy diagonal is in `NTIME (2 ^ n)`** for all sufficiently large `e`
(depending only on the universal decoder degree) and all sufficiently large `c` (depending on
`e`). -/
theorem exists_fineExpLazyDiagonal_mem_NTIME :
    ∃ e₀, ∀ e, e₀ ≤ e → ∃ c₀, ∀ c, c₀ ≤ c →
      fineExpLazyDiagonal e c ∈ NTIME encBits fun n => 2 ^ n := by
  obtain ⟨dd, ed, hacc_all⟩ := exists_computableInO_fineAccepts
  refine ⟨6 * ed + 4, fun e he => ?_⟩
  obtain ⟨db, hacc⟩ := hacc_all e
  obtain ⟨K, hbrute⟩ := exists_computableInO_fineBrute e
  refine ⟨Nat.size (12 * K), fun c hc => ?_⟩
  have hcert_le (n : ℕ) : certLen e (n + 1) ≤ 2 * 2 ^ n := by
    rw [certLen]
    nat_log
  -- 1. Certificate length in unary in time `O(2 ^ n)`
  obtain ⟨CT, CS, hℓ⟩ := exists_computableInO_certLen (e := e) (by omega) 1
  -- 2. The three tests run in `O(|enc p| + (|p.1| + 1) ^ dt)` (no unary horizon!)
  obtain ⟨d1, _, hd1⟩ := (computableInPolyTime_horizonTest c 1).exists_degree
  have hh2 : ComputableInPolyTime (fun x : List Bool =>
      decide (Nat.size x.length ≤ horizon c (2 * (undelimit x).length + 1))) encBits encBool := by
    simpa only [Nat.add_zero] using computableInPolyTime_horizonTest c 0
  obtain ⟨d2, _, hd2⟩ := hh2.exists_degree
  set dt := max d1 d2
  let Ctest : List Bool × List Bool → ℕ := fun p =>
    (encProd encBits encBits p).length + (p.1.length + 1) ^ dt + 1
  have hfst := ComputableInOWithOutput.fst encBits encBits
  have hleft (p : List Bool × List Bool) : p.1.length ≤ (encProd encBits encBits p).length := by
    simpa only [encBits_apply] using length_le_encProd_left encBits encBits p
  have hc₀ :
    ComputableInOWithOutput (fun p : List Bool × List Bool => Diagonal.shortDesc (undelimit p.1))
      (encProd encBits encBits) encBool Ctest (fun p => 3 * Ctest p) := by
    have hunf : ComputableInOWithOutput (fun p : List Bool × List Bool => undelimit p.1)
        (encProd encBits encBits) encBits
        (fun p => (encProd encBits encBits p).length)
        (fun p => (encProd encBits encBits p).length) := by
      refine ((ComputableInOWithOutput.of_linear (.of_undelimit fun _ => rfl)).comp hfst).mono 2
        (fun p => ?_) (fun p => ?_)
      all_goals
        have := hleft p
        simp only [encBits_apply]
        lia
    refine (Diagonal.computableInO_shortDesc.comp hunf).mono 3 (fun p => ?_) (fun p => ?_)
    all_goals
      have hu := (length_undelimit_le p.1).trans (hleft p)
      dsimp only [Ctest, Function.comp_apply]
      omega
  have hmono_dt {f : List Bool → Bool} {d k : ℕ} (hd : d ≤ dt)
      (hf : ComputableInDegree f encBits encBool d k) :
      ComputableInOWithOutput (fun p : List Bool × List Bool => f p.1)
        (encProd encBits encBits) encBool
        Ctest (fun p => (encProd encBits encBits p).length + (p.1.length + 1) ^ d) := by
    refine (hf.inO.comp hfst).mono_time 1 fun p => ?_
    have hpow : (p.1.length + 1) ^ d ≤ (p.1.length + 1) ^ dt :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hd
    dsimp only [Ctest, Function.comp_apply, encBits_apply]
    omega
  have hc₁ := hmono_dt (le_max_left d1 d2) hd1
  have hc₂ := hmono_dt (le_max_right d1 d2) hd2
  -- 3. Assemble the lazy verifier
  obtain ⟨SV, hV⟩ := Diagonal.exists_computableInO_lazyVerifier hacc hbrute hc₀ hc₁ hc₂
    (fun p => by dsimp only [Ctest]; omega)
  -- 4. Absorb all polynomial-in-`n` terms into `O(2 ^ n)`
  obtain ⟨Cdd, hCdd⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun m => (m + 1) ^ dd) (by fun_prop)
  obtain ⟨Cdt, hCdt⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun n => (n + 1) ^ dt) (by fun_prop)
  obtain ⟨Cdb, hCdb⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun n => (n + 2) ^ db) (by fun_prop)
  obtain ⟨Csim, hCsim⟩ := PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun n => (n + 3) ^ (6 * ed + 3)) (by fun_prop)
  set Ctotal := 2 + CT + 4 * (6 + Cdt) + (10 + Cdd + Cdb + 2560 * Csim + 5120)
  refine setOf_exists_mem_NTIME hℓ hV (C := Ctotal) fun x v hv => ?_
  set n := x.length with hn
  set V := certLen e (n + 1) with hVdef
  have hv' : v.length = V := hv
  have hVle : V ≤ 2 * 2 ^ n := hcert_le n
  have hn2n : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hCtest : Ctest (x, v) ≤ (6 + Cdt) * 2 ^ n := by
    have hdt := hCdt n
    have hlen : (encProd encBits encBits (x, v)).length ≤ 2 * n + 1 + 2 * 2 ^ n := by
      enc_len [hv', ← hn]
    simp only [Ctest, ← hn, add_mul]
    lia
  -- Simulation branch bound (when `shortDesc (undelimit x) = true`)
  have hsim_bound (hs : Diagonal.shortDesc (undelimit x) = true) :
      (Diagonal.encLazyAcceptsInput (undelimit (undelimit x), x ++ [false], v)).length +
        ((undelimit (undelimit x)).length + 1) ^ dd +
        ((x ++ [false]).length + 1) ^ db +
        (((undelimit (undelimit x)).length + 1) ^ ed + 1) ^ 6 *
          ((budget e (x ++ [false]) v + 1) * (Nat.log 2 (budget e (x ++ [false]) v + 1) + 1)) ≤
        (10 + Cdd + Cdb + 2560 * Csim + 5120) * 2 ^ n := by
    have hsh : 2 ^ (undelimit (undelimit x)).length ≤ n :=
      (of_decide_eq_true hs).trans (length_undelimit_le x)
    have hcode_le := Nat.lt_two_pow_self.le.trans hsh
    have h1 : (Diagonal.encLazyAcceptsInput (undelimit (undelimit x), x ++ [false], v)).length ≤
        10 * 2 ^ n := by
      enc_len [Diagonal.encLazyAcceptsInput, hv', ← hn]
    have h2 : ((undelimit (undelimit x)).length + 1) ^ dd ≤ Cdd * 2 ^ n :=
      (hCdd _).trans (Nat.mul_le_mul_left _ (hsh.trans ((Nat.le_succ n).trans hn2n)))
    have h3 : ((x ++ [false]).length + 1) ^ db ≤ Cdb * 2 ^ n := by
      simpa only [List.length_append, List.length_singleton, ← hn] using hCdb n
    have hmain : (((undelimit (undelimit x)).length + 1) ^ ed + 1) ^ 6 *
        ((budget e (x ++ [false]) v + 1) * (Nat.log 2 (budget e (x ++ [false]) v + 1) + 1)) ≤
        (2560 * Csim + 5120) * 2 ^ n := by
      have h1 := windowedSim_mainTerm_le (e := e) (ed := ed)
        (codeLen := (undelimit (undelimit x)).length) (y := x ++ [false]) (v := v) (by omega) <| by
          simp only [List.length_append, List.length_singleton, ← hn]
          omega
      have h2 := hCsim n
      simp only [List.length_append, List.length_singleton, ← hn] at h1
      rw [show n + 1 + 2 = n + 3 by omega, pow_succ' 2 n] at h1
      have : (2560 * Csim + 5120) * 2 ^ n = 2560 * (Csim * 2 ^ n + 2 * 2 ^ n) := by ring
      omega
    have heq : (10 + Cdd + Cdb + 2560 * Csim + 5120) * 2 ^ n =
        10 * 2 ^ n + Cdd * 2 ^ n + Cdb * 2 ^ n + (2560 * Csim + 5120) * 2 ^ n := by ring
    omega
  -- Brute-force branch bound (when `¬ Nat.size (n + 1) ≤ horizon c P`)
  have hbrute_bound (h1 : ¬Nat.size (n + 1) ≤ horizon c (2 * (undelimit x).length + 1)) :
      2 ^ (K * ((encProd encBits encBits (undelimit (undelimit x), delimit (undelimit x))).length +
        certLen e (2 * (undelimit x).length + 1))) ≤ n + 1 := by
    set P := 2 * (undelimit x).length + 1 with hP
    have hE : 2 ^ horizon c P ≤ n + 1 := by
      rw [Nat.size_le, not_lt] at h1
      exact h1
    have hcode_le := length_undelimit_le (undelimit x)
    have hP2 : P + 1 ≤ 2 ^ P := Nat.lt_two_pow_self
    have hcertP : certLen e P ≤ 2 ^ P :=
      Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.sub_le _ _)
    have hlen : (encProd encBits encBits (undelimit (undelimit x), delimit (undelimit x))).length +
        certLen e P ≤ 4 * 2 ^ P := by
      have : (encProd encBits encBits (undelimit (undelimit x), delimit (undelimit x))).length ≤
          3 * P + 1 := by
        enc_len
      omega
    have hKpow : 4 * K ≤ 2 ^ c := by
      have : 4 * K < 2 ^ (12 * K).size := (by omega : 4 * K ≤ 12 * K).trans_lt (Nat.lt_size_self _)
      nat_log
    have hexp : K * ((encProd encBits encBits (undelimit (undelimit x),
      delimit (undelimit x))).length +
        certLen e P) ≤ horizon c P := by
      have h4 : K * ((encProd encBits encBits
          (undelimit (undelimit x), delimit (undelimit x))).length +
          certLen e P) ≤ (4 * K) * 2 ^ P := by
        nlinarith
      rw [horizon]
      nat_log
    exact (Nat.pow_le_pow_right Nat.one_lt_two.le hexp).trans hE
  simp only [encBits_apply, ← hn]
  refine LazyDiagonal.verifier_branch_bound (B := 0) hn2n le_rfl hCtest hsim_bound fun h => ?_
  rw [length_delimit]
  simpa only [Nat.add_zero] using hbrute_bound h

/-! ### Fine exponential hierarchy theorems -/

/-- **Fine nondeterministic exponential time hierarchy** ([Zak1983]; [Williams2014], Section 3,
p. 8): there is an explicit constant `k` such that `NTIME (2 ^ n / (n + 1) ^ k)` is strictly
contained in `NTIME (2 ^ n)` on bit strings. -/
theorem exists_NTIME_two_pow_div_pow_ssubset :
    ∃ k : ℕ, NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k) ⊂ NTIME encBits fun n => 2 ^ n := by
  obtain ⟨e₀, he₀⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨c₀, hc₀⟩ := he₀ e₀ le_rfl
  refine ⟨e₀ + 1, (Set.ssubset_iff_of_subset (NTIME_mono fun n => Nat.div_le_self _ _)).mpr
    ⟨fineExpLazyDiagonal e₀ c₀, hc₀ c₀ le_rfl, fineExpLazyDiagonal_notMem_NTIME e₀ c₀⟩⟩

/-- Subexponential savings lose more than every polynomial factor: for real `δ > 0`, `c₀ > 0` and
every `k`, eventually `⌊2 ^ (n - c₀ * n ^ δ)⌋₊ ≤ 2 ^ n / (n + 1) ^ k`. -/
theorem eventually_floor_two_pow_sub_rpow_le {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ ≤ 2 ^ n / (n + 1) ^ k := by
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 1 1
    (K := ((k : ℝ) + 1) / c₀) (by positivity) hδ
  filter_upwards [hlog] with n hn
  have h1 : ((k : ℝ) + 1) * ((Nat.log 2 (n + 1) : ℝ) + 1) ≤ c₀ * (n : ℝ) ^ δ := by
    rw [pow_one] at hn
    have := mul_le_mul_of_nonneg_left hn hc₀.le
    rw [← mul_assoc, mul_div_cancel₀ _ hc₀.ne'] at this
    push_cast at this
    exact this
  have h2 : ((n + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ (c₀ * (n : ℝ) ^ δ) := by
    have hlt : (n + 1 : ℕ) ≤ 2 ^ (Nat.log 2 (n + 1) + 1) :=
      (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 1)).le
    have hltR : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1 : ℕ) := by
      exact_mod_cast hlt
    have hpow : ((n + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ ((k * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ) := by
      calc ((n + 1 : ℕ) : ℝ) ^ k
          ≤ ((2 : ℝ) ^ (Nat.log 2 (n + 1) + 1 : ℕ)) ^ k :=
            pow_le_pow_left₀ (by positivity) hltR k
        _ = (2 : ℝ) ^ (k * (Nat.log 2 (n + 1) + 1) : ℕ) := by
            rw [← pow_mul, mul_comm]
        _ = (2 : ℝ) ^ ((k * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    have hexp : ((k * (Nat.log 2 (n + 1) + 1) : ℕ) : ℝ) ≤ c₀ * (n : ℝ) ^ δ := by
      have hk : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hpos : (0 : ℝ) ≤ (Nat.log 2 (n + 1) : ℝ) + 1 := by positivity
      push_cast
      exact (mul_le_mul_of_nonneg_right hk hpos).trans h1
    exact hpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hprodR : (⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k ≤
      ((2 ^ n : ℕ) : ℝ) := by
    calc (⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k
        ≤ (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) * ((n + 1 : ℕ) : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg (by norm_num) _))
            (by positivity)
      _ ≤ (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) * (2 : ℝ) ^ (c₀ * (n : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (n : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
      _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
  have hprodN : ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ * (n + 1) ^ k ≤ 2 ^ n := by
    exact_mod_cast hprodR
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))).2 hprodN

/-- **Subexponential-savings nondeterministic time hierarchy**: for every real `δ > 0` and
`c₀ > 0`, `NTIME (⌊2 ^ (n - c₀ * n ^ δ)⌋₊) ⊂ NTIME (2 ^ n)` on bit strings. -/
theorem NTIME_two_pow_sub_rpow_ssubset {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) :
    NTIME encBits (fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊) ⊂
      NTIME encBits fun n => 2 ^ n := by
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  exact lt_of_le_of_lt
    (NTIME_mono_of_eventually_le (eventually_floor_two_pow_sub_rpow_le hδ hc₀ k)) hss

/-- **The subexponential-savings hierarchy at arbitrarily large lengths**: for every real `δ > 0`
and `c₀ > 0`, some problem in `NTIME (2 ^ n)` on bit strings differs from every problem in
`NTIME (⌊2 ^ (n - c₀ * n ^ δ)⌋₊)` at inputs of arbitrarily large length. In particular no
problem agreeing with it on all long inputs lies in the smaller class. -/
theorem exists_mem_NTIME_two_pow_forall_exists_length_ge {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) :
    ∃ H ∈ NTIME encBits (fun n => 2 ^ n), ∀ B ∈ NTIME encBits
      (fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊), ∀ N₀ : ℕ,
        ∃ y : List Bool, N₀ ≤ y.length ∧ ¬ (y ∈ H ↔ y ∈ B) := by
  obtain ⟨e₀, he₀⟩ := exists_fineExpLazyDiagonal_mem_NTIME
  obtain ⟨c, hc⟩ := he₀ e₀ le_rfl
  refine ⟨fineExpLazyDiagonal e₀ c, hc c le_rfl, fun B hB N₀ => ?_⟩
  exact exists_length_ge_fineExpLazyDiagonal_disagree e₀ c
    (NTIME_mono_of_eventually_le (eventually_floor_two_pow_sub_rpow_le hδ hc₀ (e₀ + 1)) hB) N₀

end Cslib.Complexity

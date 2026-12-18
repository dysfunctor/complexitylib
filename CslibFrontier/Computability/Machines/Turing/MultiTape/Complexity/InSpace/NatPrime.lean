/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.Nat.FindCode
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.NumberTheory.Bertrand

/-!
# Native primality testing and bounded prime search

Trial division stores the candidate, one binary divisor counter and a Boolean accumulator.
The counted loop does not construct a list of divisors. Running time is unrestricted; all
counters, inputs and outputs are charged in the native work-space certificates.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

namespace PrimeSearch

/-- Candidate, divisor and whether all earlier tested divisors failed to divide it. -/
structure TrialState where
  /-- The candidate natural number being tested. -/
  candidate : ℕ
  /-- The next divisor to test. -/
  divisor : ℕ
  /-- Whether all previously tested proper divisors failed to divide the candidate. -/
  ok : Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `TrialState` as `(candidate, (divisor, ok))`: framed binary `candidate`
(`encNat`), framed binary `divisor` (`encNat`), and accumulated primality test bit (`encBool`). -/
enc_structure encTrialState : TrialState where
  candidate : encNat, divisor : encNat, ok : encBool

/-- One trial-division iteration. Divisors at or above the candidate have no effect. -/
@[expose] def trialStep (q : TrialState) : TrialState :=
  ⟨q.candidate, q.divisor + 1,
    q.ok && decide (q.divisor < q.candidate → q.candidate % q.divisor ≠ 0)⟩

/-- The counted trial-division run. -/
@[expose] def trialRun (n k : ℕ) : TrialState := trialStep^[k] ⟨n, 2, true⟩

@[simp] theorem trialRun_zero (n : ℕ) : trialRun n 0 = ⟨n, 2, true⟩ := rfl

theorem trialRun_succ (n k : ℕ) : trialRun n (k + 1) = trialStep (trialRun n k) :=
  Function.iterate_succ_apply' _ _ _

@[simp] theorem trialRun_candidate (n k : ℕ) : (trialRun n k).candidate = n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trialRun_succ]; exact ih

@[simp] theorem trialRun_divisor (n k : ℕ) : (trialRun n k).divisor = 2 + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trialRun_succ]; change (trialRun n k).divisor + 1 = 2 + (k + 1); omega

/-- Exactly the tested proper divisors contribute to the Boolean accumulator. -/
theorem trialRun_true_iff (n k : ℕ) :
    (trialRun n k).ok = true ↔ ∀ i < k, 2 + i < n → n % (2 + i) ≠ 0 := by
  induction k with
  | zero => simp [trialRun]
  | succ k ih =>
    rw [trialRun_succ]
    simp only [trialStep, trialRun_candidate, trialRun_divisor, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [ih]
    constructor
    · rintro ⟨hold, hlast⟩ i hi hproper
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact hold i hlt hproper
      · exact hlast hproper
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-- Trial division, including the explicit lower bound on prime candidates. -/
@[expose] def isPrime (n : ℕ) : Bool := decide (2 ≤ n) && (trialRun n n).ok

theorem isPrime_eq (n : ℕ) : isPrime n = decide n.Prime := by
  apply Bool.eq_iff_iff.mpr
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, trialRun_true_iff, Nat.prime_def_lt']
  refine ⟨fun ⟨hn, h⟩ => ⟨hn, fun m hm hmn hdvd => ?_⟩,
    fun ⟨hn, h⟩ => ⟨hn, fun i _ hip hmod => h (2 + i) (by omega) hip (Nat.dvd_of_mod_eq_zero hmod)⟩⟩
  exact h (m - 2) (by omega) (by omega)
    (by simpa only [Nat.add_sub_cancel' hm] using Nat.mod_eq_zero_of_dvd hdvd)

private theorem trialStep_inSpace :
    ComputableInSpaceWithOutput trialStep encTrialState encTrialState
      (fun q => (encTrialState q).length) := by
  refine (show ComputableInSpaceWithOutput (fun q : TrialState =>
      ⟨q.candidate, q.divisor + 1,
        q.ok && if q.divisor < q.candidate then decide (q.candidate % q.divisor ≠ 0) else true⟩)
      encTrialState encTrialState fun q => (encTrialState q).length by space).of_enc_eq fun q => ?_
  by_cases h : q.divisor < q.candidate <;> simp [trialStep, h]

/-- Native trial division uses space linear in the candidate's binary encoding. -/
theorem isPrime_inSpace :
    ComputableInSpaceWithOutput isPrime encNat encBool (fun n => (encNat n).length) := by
  have hstates (n k : ℕ) (hk : k ≤ n) :
      (encTrialState (trialStep^[k] ⟨n, 2, true⟩)).length ≤ 16 * ((encNat n).length + 1) := by
    change (encTrialState (trialRun n k)).length ≤ _
    have hd := length_encNat_mono (show 2 + k ≤ n + 2 by omega)
    have hsum := length_encNat_add_le_add n 2
    have htwo : (encNat 2).length = 2 := rfl
    have hb : (encBool (trialRun n k).ok).length = 1 := by simp
    enc_len [encTrialState_apply, encTrialStateFields, trialRun_candidate, trialRun_divisor] at *
  have hid : ComputableInSpaceWithOutput (fun n : ℕ => n) encNat encNat
      (fun n => (encNat n).length) := budget_id (.refl _)
  have hrun := budget_iterate hid (encTrialState_mk_budget hid (budget_const 2) (budget_const true))
    trialStep_inSpace hstates (.of_le_linear 16 16 fun _ => le_rfl)
  exact (budget_boolAnd (budget_natLe (budget_const 2) hid)
    (encTrialState_ok_budget hrun)).of_enc_eq fun _ => rfl

/-- Search a bounded number of candidates, without materializing their list. -/
@[expose] def boundedFirstPrime (lower bound : ℕ) : ℕ :=
  (Cslib.findCode isPrime lower (bound + 1)).getD 0

/-- A bounded search returns the least prime at or above its lower bound, provided the bound
covers that prime. The search uses `bound + 1` candidates starting at `lower`. -/
theorem boundedFirstPrime_eq (lower bound p : ℕ) (hlo : lower ≤ p) (hbound : p ≤ bound)
    (hp : p.Prime) (hmin : ∀ q, lower ≤ q → q < p → ¬q.Prime) :
    boundedFirstPrime lower bound = p := by
  have hi : p - lower < (List.range' lower (bound + 1)).length := by
    simp only [List.length_range']
    omega
  have hp' : (List.range' lower (bound + 1)).find? isPrime = some p := by
    refine List.find?_eq_some_iff_getElem.mpr ⟨?_, p - lower, hi, ?_, ?_⟩
    · simp [isPrime_eq, hp]
    · rw [List.getElem_range']
      omega
    · intro j hj
      rw [List.getElem_range', isPrime_eq]
      have hnot := hmin (lower + j) (by omega) (by omega)
      simp [hnot]
  simp [boundedFirstPrime, Cslib.findCode_eq, hp']

/-- The bounded implementation agrees with `Nat.find` rather than merely returning some prime. -/
theorem boundedFirstPrime_eq_find (lower bound : ℕ)
    (h : ∃ p, lower ≤ p ∧ p.Prime) (hbound : Nat.find h ≤ bound) :
    boundedFirstPrime lower bound = Nat.find h := by
  have hp := Nat.find_spec h
  apply boundedFirstPrime_eq lower bound (Nat.find h) hp.1 hbound hp.2
  intro q hlo hlt hprime
  have hmin := Nat.find_min' h ⟨hlo, hprime⟩
  omega

/-- Both search counters are binary and the primality test is uniform in the candidate. -/
theorem boundedFirstPrime_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => boundedFirstPrime q.1 q.2)
      (encProd encNat encNat) encNat (fun q => (encProd encNat encNat q).length) := by
  have htest := budget_comp_linear isPrime_inSpace (snd encUnit encNat)
  have hargs := budget_prod (budget_const (encB := encUnit) ())
    (budget_prod (fst encNat encNat) (budget_natSucc (snd encNat encNat)))
  have hrun := budget_comp_linear (ComputableInSpaceWithOutput.findCode htest) hargs
  exact (budget_optionGetD 0 hrun).of_enc_eq fun _ => rfl

/-- The least prime above `2 ^ m`. -/
@[expose] def firstPrimeAboveTwoPow (m : ℕ) : ℕ :=
  boundedFirstPrime (2 ^ m + 1) (2 ^ (m + 1))

theorem firstPrimeAboveTwoPow_spec (m : ℕ) :
    (firstPrimeAboveTwoPow m).Prime ∧ 2 ^ m < firstPrimeAboveTwoPow m ∧
      firstPrimeAboveTwoPow m ≤ 2 ^ (m + 1) := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m) (by positivity)
  have h : ∃ p, 2 ^ m + 1 ≤ p ∧ p.Prime := ⟨p, hlt, hp⟩
  have hb : Nat.find h ≤ 2 ^ (m + 1) :=
    (Nat.find_min' h ⟨hlt, hp⟩).trans (hle.trans_eq (pow_succ' 2 m).symm)
  have he : firstPrimeAboveTwoPow m = Nat.find h :=
    boundedFirstPrime_eq_find _ _ h hb
  rw [he]
  exact ⟨(Nat.find_spec h).2, (Nat.find_spec h).1, hb⟩

end PrimeSearch

/-- Primality with a runtime binary candidate, certified by actual trial division. -/
theorem natPrime : ComputableInSpaceWithOutput (fun n : ℕ => decide n.Prime) encNat encBool
    (fun n => (encNat n).length) :=
  PrimeSearch.isPrime_inSpace.of_enc_eq fun n => by rw [PrimeSearch.isPrime_eq]

end Turing.MultiTapeTM.ComputableInSpaceWithOutput

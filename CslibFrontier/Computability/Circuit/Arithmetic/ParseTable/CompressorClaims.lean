/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ClaimColumns
public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Public exponent claims and independent private completions

For a fixed history and assignment of shared bits, a private job rejects its hidden
assignment or returns the exponent vector of its local monomial. The public path
guesses one vector per position and adds the exponents. Partitioning the hidden
assignments by these guesses gives precisely the weighted private completion count.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14, checking the private counts][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

/-- An exponent for each scalar, supplied in a fixed-width word. -/
abbrev Claim (scalars width : ℕ) := Fin scalars → Fin (2 ^ width)

/-- Number of hidden witnesses that accept the local job and verify the claimed vector. -/
noncomputable def multiplicity {G A : Type*} (test : A → Option G) (claim : G) : ℕ :=
  Nat.card {x : A // test x = some claim}

/-- Summing a weight over successful local assignments can be done by publicly claiming
the label and independently counting the private witnesses that verify it. -/
theorem sum_by_claim {G A R : Type*} [Fintype G] [Fintype A] [Semiring R]
    (test : A → Option G) (weight : G → R) :
    ∑ x, (test x).elim 0 weight = ∑ g, (multiplicity test g : R) * weight g := by
  classical
  have one (g : G) : (multiplicity test g : R) * weight g =
      ∑ x : A, if test x = some g then weight g else 0 := by
    rw [multiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← Finset.sum_filter]
    simp [nsmul_eq_mul]
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  cases ht : test x with
  | none => simp
  | some g => simp

/-- Tally obtained by adding all local exponents of each compressor scalar. -/
@[expose] def totals {P : Type*} [Fintype P] {k bits : ℕ} (claims : P → Claim k bits)
    (i : Fin k) : ℕ :=
  ∑ j, (claims j i).val

/-- Even the maximal public guesses fit if the counter holds the number of positions
times the maximum single exponent. This bound includes rejected guesses. -/
theorem totals_le {P : Type*} [Fintype P] {k bits : ℕ} (claims : P → Claim k bits) (i : Fin k) :
    totals claims i ≤ Fintype.card P * (2 ^ bits - 1) := by
  unfold totals
  calc
    _ ≤ ∑ _ : P, (2 ^ bits - 1) := Finset.sum_le_sum fun j _ => by
      have := (claims j i).isLt
      omega
    _ = _ := by simp

/-- The original product of local contractions equals the sum over all public claims.
Private multiplicities multiply and the public weight needs only the global tally. -/
theorem product_eq_claim_sum {P R : Type*} [Fintype P] [DecidableEq P] [CommSemiring R]
    {A : P → Type*} [∀ j, Fintype (A j)] {k bits : ℕ} (scalar : Fin k → R)
    (test : (j : P) → A j → Option (Claim k bits)) :
    ∏ j, ∑ x, (test j x).elim 0 (fun g => ∏ i, scalar i ^ (g i).val) =
      ∑ claims : P → Claim k bits, (∏ j, (multiplicity (test j) (claims j) : R)) *
        ∏ i, scalar i ^ totals claims i := by
  classical
  simp_rw [sum_by_claim]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro claims _
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum, totals]

/-- Realizing each local fiber by an actual private machine gives the same multiplicity
for the entire list of issued jobs, even when two jobs have identical input bits. -/
theorem privateWeight_eq {jobs k bits : ℕ} {A : Fin jobs → Type*}
    (test : (j : Fin jobs) → A j → Option (Claim k bits)) (n : ℕ)
    (d : Turing.MultiTapeTM.Universal.Desc) (input : Fin jobs → Claim k bits → List Bool)
    (claims : Fin jobs → Claim k bits)
    (hlocal : ∀ j, WordRAM.RegisterTrace.BinaryChoice.privateWeight n d [input j (claims j)] =
      (multiplicity (test j) (claims j) : ℤ)) :
    WordRAM.RegisterTrace.BinaryChoice.privateWeight n d (List.ofFn fun j => input j (claims j)) =
      ∏ j, (multiplicity (test j) (claims j) : ℤ) := by
  rw [WordRAM.RegisterTrace.BinaryChoice.privateWeight_ofFn]
  exact Finset.prod_congr rfl fun j _ => hlocal j

open WordRAM WordRAM.RegisterTrace.BinaryChoice

/-- From the individual physical claim words, a ten-register program constructs
the packed input to the public monomial counter. Its code depends only on the
number of scalars, and every output memory word is bounded at the same width. -/
theorem pack_claims {w raw base k jobs bits limit : ℕ} (g : Fin jobs → Claim k bits)
    (x : Data 10) (hx : x.Bounded w) (hr : ClaimColumns.Ready x raw jobs base limit)
    (_hs : Fits w (raw + k * jobs)) (hd : Fits w (base + k)) (hl : Fits w limit)
    (_h1 : Fits w 1) (hsep : raw + k * jobs ≤ base) (hcap : jobs * (2 ^ bits - 1) ≤ limit)
    (hread : ∀ (i : Fin k) (j : Fin jobs), x.mem (raw + i.val * jobs + j.val) = (g j i).val) :
    ∃ y, ExecWithin w (ClaimColumns.table k) x y (k * (9 * jobs + 11) + 1) ∧ y.Bounded w ∧
      (∀ i : Fin k, y.mem (base + i.val) = totals g i) ∧
      ∀ a, a < base ∨ base + k ≤ a → y.mem a = x.mem a := by
  have physical (i : Fin k) : ArrayCopySum.wordSum x.mem (raw + i.val * jobs) jobs =
      totals g i := by
    unfold ArrayCopySum.wordSum totals
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => hread i j
  obtain ⟨y, hy, _, sums, frame, -⟩ := ClaimColumns.table_exec k x hr hd hl
    (hr.len_eq ▸ hx.1 _) hsep
    (fun i hi => (physical ⟨i, hi⟩).trans_le ((totals_le g ⟨i, hi⟩).trans
      (by simpa only [Fintype.card_fin] using hcap)))
  exact ⟨y, hy, hy.bounded hx, fun i => (sums _ i.isLt).trans (physical i), frame⟩

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

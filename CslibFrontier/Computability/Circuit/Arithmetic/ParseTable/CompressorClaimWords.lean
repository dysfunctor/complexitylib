/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords.Weighted
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Physical guesses for the compressor exponents

The public machine can draw unrestricted words and reject those that exceed the
local exponent width. The accepted arrays encode the typed private-job claims
bijectively, including when the scalar list or the job list is empty.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

open WordRAM Cslib.Probability
open WordRAM.GuessFrame.PackedWords

/-- Hardware words in column-major order. -/
abbrev Words (k jobs w : ℕ) := Fin (k * jobs) → BitString w

/-- Every word can be supplied as a local exponent of the given width. -/
def Admitted {k jobs w : ℕ} (bits : ℕ) (xs : Words k jobs w) : Prop :=
  ∀ q, (BitString.equivFin w (xs q)).val < 2 ^ bits

/-- Decode a validated table into the private jobs' exponent claims. -/
def claimEquiv (k jobs w bits : ℕ) (hw : bits ≤ w) :
    {xs : Words k jobs w // Admitted bits xs} ≃ (Fin jobs → Claim k bits) where
  toFun xs j i := ⟨_, xs.property (finProdFinEquiv (i, j))⟩
  invFun g :=
    ⟨fun q => (BitString.equivFin w).symm
      ((g (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1).castLE
        (Nat.pow_le_pow_right (by decide) hw)), by
      intro q
      simp only [Equiv.apply_symm_apply, Fin.val_castLE]
      exact Fin.isLt _⟩
  left_inv xs := by
    apply Subtype.ext
    funext q
    apply (BitString.equivFin w).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply, Fin.val_castLE, Prod.mk.eta]
  right_inv g := by
    funext j i
    apply Fin.ext
    simp

/-- In an exact-width array each word already fits. The entry of scalar `i` at job `j`
is at offset `i * jobs + j`. -/
@[expose] def guessedClaims {k jobs bits : ℕ} (xs : Words k jobs bits) (j : Fin jobs) :
    Claim k bits :=
  fun i => BitString.equivFin bits (xs ⟨i.val * jobs + j.val, by
    rw [Nat.mul_comm i.val]
    exact Nat.mul_add_lt_mul_of_lt_of_lt i.isLt j.isLt⟩)

/-- Exact-width arrays enumerate all claim assignments in any numbering of the jobs. -/
def guessedClaimsEquiv (k bits : ℕ) {jobs : ℕ} {V : Type*} (e : V ≃ Fin jobs) :
    Words k jobs bits ≃ (V → Claim k bits) :=
  ((Equiv.subtypeUnivEquiv (p := Admitted (k := k) (jobs := jobs) (w := bits) bits)
    (fun xs i => (BitString.equivFin bits (xs i)).isLt)).symm.trans
      (claimEquiv k jobs bits bits le_rfl)).trans (Equiv.arrowCongr e.symm (Equiv.refl _))

theorem guessedClaimsEquiv_apply (k bits : ℕ) {jobs : ℕ} {V : Type*} (e : V ≃ Fin jobs)
    (xs : Words k jobs bits) :
    guessedClaimsEquiv k bits e xs = fun u => guessedClaims xs (e u) := by
  funext u i
  change BitString.equivFin bits (xs (finProdFinEquiv (i, e u))) = _
  unfold guessedClaims
  congr 2
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  rw [Nat.mul_comm, Nat.add_comm]

/-- Reindexing the jobs leaves each scalar's total exponent unchanged. -/
theorem totals_guessedClaims {k jobs bits : ℕ} {V : Type*} [Fintype V]
    (e : V ≃ Fin jobs) (xs : Words k jobs bits) :
    totals (guessedClaims xs) = fun i => ∑ u, (guessedClaimsEquiv k bits e xs u i).val := by
  rw [guessedClaimsEquiv_apply]
  funext i
  unfold totals
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

/-- The packed writer puts each decoded claim at the address read by the tally program. -/
theorem install_claim {k jobs w bits : ℕ} (hw : bits ≤ w)
    (xs : {xs : Words k jobs w // Admitted bits xs}) (mem : ℕ → ℕ) (base : ℕ)
    (i : Fin k) (j : Fin jobs) :
    install mem base xs.val (base + i.val * jobs + j.val) =
      (claimEquiv k jobs w bits hw xs j i).val := by
  have addr : base + i.val * jobs + j.val = base + (finProdFinEquiv (i, j)).val := by
    change base + i.val * jobs + j.val = base + (j.val + jobs * i.val)
    ac_rfl
  rw [addr, install_read]
  rfl

open Classical in
/-- The native bound scan accepts exactly the canonical exponent encodings on memory
installed by the packed word generator. Rejected tables have the same scan clock. -/
theorem validate_words {k jobs w bits : ℕ} (hw : bits ≤ w) (xs : Words k jobs w)
    (mem : ℕ → ℕ) (base : ℕ) (hs : Fits w (base + k * jobs)) (h1 : Fits w 1) :
    ∃ y, ExecWithin w BoundedWordScan.boundCode
        (BoundedWordScan.initial base (k * jobs) (2 ^ bits - 1) (install mem base xs)) y
        (8 * (k * jobs) + 5) ∧ y.mem = install mem base xs ∧
        y.regs BoundedWordScan.Reg.verdict = (decide (Admitted bits xs)).toNat := by
  classical
  have hlimit : Fits w (2 ^ bits - 1) :=
    (Nat.sub_lt (Nat.two_pow_pos bits) Nat.one_pos).trans_le
      (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨y, hy, hm, -, -, -, hv, -⟩ := BoundedWordScan.bound_exec
    (base := base) (count := k * jobs) (limit := 2 ^ bits - 1)
    (BoundedWordScan.initial base (k * jobs) (2 ^ bits - 1) (install mem base xs))
    rfl rfl rfl hs hlimit
    (fun j hj => by
      change Fits w (install mem base xs (base + (⟨j, hj⟩ : Fin (k * jobs)).val))
      rw [install_read]
      exact (BitString.equivFin w _).isLt) h1
  change y.mem = install mem base xs at hm
  change _ = (decide (∀ j < k * jobs, install mem base xs (base + j) ≤ 2 ^ bits - 1)).toNat
    at hv
  refine ⟨y, hy.mono (by omega), hm, ?_⟩
  rw [hv]
  congr 2
  apply propext
  constructor
  · intro h q
    have hq := h q.val q.isLt
    rw [install_read] at hq
    have := Nat.two_pow_pos bits
    omega
  · intro h j hj
    have hq := h ⟨j, hj⟩
    rw [install_read mem base xs ⟨j, hj⟩]
    omega

/-- A fixed suffix can count native claim guesses by summing its weights over the
typed job claims. Every rejected physical encoding contributes zero. -/
theorem sum_words {k jobs w bits : ℕ} {R : Type*} [AddCommMonoid R] (hw : bits ≤ w)
    (weight : (Fin jobs → Claim k bits) → R) (raw : Words k jobs w → R)
    (hgood : ∀ xs, raw xs.val = weight (claimEquiv k jobs w bits hw xs))
    (hbad : ∀ xs, ¬Admitted bits xs → raw xs = 0) :
    ∑ xs, raw xs = ∑ g, weight g := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (Admitted bits) raw]
  have hz : ∑ xs : {xs : Words k jobs w // ¬Admitted bits xs}, raw xs.val = 0 :=
    Finset.sum_eq_zero fun xs _ => hbad _ xs.property
  rw [hz, add_zero]
  exact Fintype.sum_equiv (claimEquiv k jobs w bits hw) _ _ hgood

open WordRAM.RegisterTrace.BinaryChoice

/-- When the suffix rejects malformed exponents and counts the private completions on
valid tables, a single native public program sums its multiplicity once per typed
claim assignment. The clock charges all the unrestricted physical word guesses. -/
theorem completed_draw_count {k jobs w bits r : ℕ} (hw : bits ≤ w)
    (verify : Code .exact r) (out : Fin r) (base T clock : ℕ) (x : Data r)
    (weight : (Fin jobs → Claim k bits) → ℕ) (raw : Words k jobs w → ℕ)
    (keep : ℕ → Prop) (hs : Fits w (base + k * jobs)) (h1 : Fits w 1) (hx : x.Bounded w)
    (hsep : ∀ j, keep j → j < base ∨ base + k * jobs ≤ j)
    (ht : ticks w (k * jobs) + T + 1 ≤ clock)
    (hgood : ∀ xs, raw xs.val = weight (claimEquiv k jobs w bits hw xs))
    (hbad : ∀ xs, ¬Admitted bits xs → raw xs = 0)
    (suffix : ∀ xs, let init : Data r := ⟨x.regs, install x.mem base xs⟩
      ∃ (d : ℕ) (law : PMF Bool), ExecRandLaw w verify init
          (fun y => ∀ j, keep j → y.mem j = init.mem j) T d (fun y => decide (y.regs out = 1)) law ∧
        AtDepth d (codeComp w verify init) ∧ law true = (raw xs : ENNReal) / 2 ^ d) :
    (∑ slots : Fin clock → Slot w,
      (replay w ((checked verify).program (checkedOut out)) clock slots
        (.running ⟨0, checkedInput w base (k * jobs) x⟩)).elim 0 (fun c => c.accepts.toNat)) =
      ∑ g, weight g :=
  (weighted_completed_count verify out w base (k * jobs) T clock x raw keep
    hs h1 hx hsep ht suffix).2.trans (sum_words hw weight raw hgood hbad)

/-- On every accepted packed array, the physical accumulator computes all the
monomial exponents required by the counter, preserving the rest of memory. -/
theorem pack_drawn_words {k jobs w bits raw base limit : ℕ} (hw : bits ≤ w)
    (xs : {xs : Words k jobs w // Admitted bits xs}) (mem : ℕ → ℕ) (x : Data 10)
    (hm : x.mem = install mem raw xs.val) (hx : x.Bounded w)
    (hr : ClaimColumns.Ready x raw jobs base limit) (hs : Fits w (raw + k * jobs))
    (hd : Fits w (base + k)) (hl : Fits w limit) (h1 : Fits w 1)
    (sep : raw + k * jobs ≤ base) (hcap : jobs * (2 ^ bits - 1) ≤ limit) :
    ∃ y, ExecWithin w (ClaimColumns.table k) x y (k * (9 * jobs + 11) + 1) ∧ y.Bounded w ∧
      (∀ i : Fin k, y.mem (base + i.val) = totals (claimEquiv k jobs w bits hw xs) i) ∧
      ∀ a, a < base ∨ base + k ≤ a → y.mem a = x.mem a :=
  pack_claims _ x hx hr hs hd hl h1 sep hcap fun i j =>
    hm ▸ install_claim hw xs mem raw i j

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

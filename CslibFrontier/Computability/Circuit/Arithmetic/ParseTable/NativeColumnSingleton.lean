/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BoundaryDescription
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BoundaryDescription
public import CslibFrontier.Computability.WordRAM.ArrayCompare
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
public import CslibFrontier.Computability.WordRAM.Trace.BinaryChoice
public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount
import Mathlib.Tactic.FinCases

/-!
# The singleton path at the distinguished boundary index

The native path compares the actual boxed index in the input description to
the stored distinguished index. This path requires no random word or bit.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeColumnSingleton

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.Probability CartierRow ArrayCompare

/-- Exact physical equality of the boxed rows is equality of the original boundary indices. -/
theorem rows_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {h b H : ℕ}
    (param : ι ≃ Fin h) (target seed : Index ι (Fin b) H)
    (mem : ℕ → ℕ) (left right : ℕ)
    (ht : ∀ j : Fin (h + 2), mem (left + j.val) = indexWords param (Equiv.refl _) target j)
    (hs : ∀ j : Fin (h + 2), mem (right + j.val) = indexWords param (Equiv.refl _) seed j) :
    (∀ j < h + 2, mem (left + j) = mem (right + j)) ↔ target = seed := by
  constructor
  · intro he
    apply (indexWordEquiv param (Equiv.refl _)).injective
    apply Subtype.ext
    funext j
    change indexWords param (Equiv.refl _) target j = indexWords param (Equiv.refl _) seed j
    rw [← ht j, ← hs j]
    exact he _ j.isLt
  · rintro rfl j hj
    exact (ht ⟨j, hj⟩).trans (hs ⟨j, hj⟩).symm

/-- The fixed deterministic comparison program used for the singleton branch. -/
def program : WordRAM.Program .exact 8 := ArrayCompare.code.program verdict

/-- The singleton comparison is read-only, and its Boolean result detects the exact
distinguished boxed row. -/
theorem exec {ι : Type*} [Fintype ι] [DecidableEq ι] {w h b H : ℕ}
    (param : ι ≃ Fin h) (target seed : Index ι (Fin b) H) (mem : ℕ → ℕ) (left right : ℕ)
    (hleft : Fits w (left + (h + 2))) (hright : Fits w (right + (h + 2)))
    (ht : ∀ j : Fin (h + 2), mem (left + j.val) = indexWords param (Equiv.refl _) target j)
    (hs : ∀ j : Fin (h + 2), mem (right + j.val) = indexWords param (Equiv.refl _) seed j) :
    ∃ y, ExecWithin w ArrayCompare.code (initial left right (h + 2) mem) y
        (10 * (h + 2) + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ target = seed) := by
  obtain ⟨y, hy, hm, hyBound, hv⟩ :=
    ArrayCompare.exec left right (h + 2) mem hleft hright
  exact ⟨y, hy, hm, hyBound, hv.trans (rows_eq param target seed mem left right ht hs)⟩

/-- The comparator registers and memory fit when both row intervals fit. -/
theorem initial_bounded {w h left right : ℕ} (mem : ℕ → ℕ)
    (hl : Fits w (left + (h + 2))) (hr : Fits w (right + (h + 2)))
    (hmem : ∀ j, Fits w (mem j)) : (initial left right (h + 2) mem).Bounded w := by
  have hL : Fits w left := hl.of_le (by omega)
  have hR : Fits w right := hr.of_le (by omega)
  have hh : Fits w (h + 2) := hl.of_le (by omega)
  have h1 : Fits w 1 := hl.of_le (by omega)
  have h0 := fits_zero w
  refine ⟨fun i => ?_, hmem⟩
  fin_cases i <;> first | exact hL | exact hR | exact hh | exact h1 | exact h0

/-- The unweighted completed public trace count for the singleton. -/
noncomputable def traceCount (w h left right clock : ℕ) (mem : ℕ → ℕ) : ℕ :=
  ∑ slots : Fin clock → Cslib.WordRAM.RegisterTrace.BinaryChoice.Slot w,
    (replay w program clock slots (.running ⟨0, initial left right (h + 2) mem⟩)).elim
      0 (fun c => c.accepts.toNat)

private theorem sum_toNat_count {α : Type*} (xs : List α) (f : α → Bool) :
    (xs.map (fun a => (f a).toNat)).sum = (xs.map f).count true := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h, ih, Nat.add_comm]

open Classical in
/-- The native singleton contributes exactly one accepted public trace when the two
boundary indices agree, and zero otherwise. -/
theorem traceCount_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {w h b H clock : ℕ}
    (param : ι ≃ Fin h) (target seed : Index ι (Fin b) H) (mem : ℕ → ℕ) (left right : ℕ)
    (hleft : Fits w (left + (h + 2))) (hright : Fits w (right + (h + 2)))
    (ht : ∀ j : Fin (h + 2), mem (left + j.val) = indexWords param (Equiv.refl _) target j)
    (hs : ∀ j : Fin (h + 2), mem (right + j.val) = indexWords param (Equiv.refl _) seed j)
    (hmem : ∀ j, Fits w (mem j)) (hclock : 10 * (h + 2) + 3 ≤ clock) :
    traceCount w h left right clock mem = (decide (target = seed)).toNat := by
  obtain ⟨y, hy, _, hb, hv⟩ := exec param target seed mem left right hleft hright ht hs
  let value := decide (target = seed)
  let read (y : Data 8) := decide (y.regs verdict = 1)
  have hread : read y = value := Bool.decide_congr hv
  have law : ExecRandLaw w ArrayCompare.code (initial left right (h + 2) mem)
      (fun z => z.regs verdict ≤ 1) (10 * (h + 2) + 2) 0 read (PMF.pure value) := by
    rw [← hread]
    exact ExecRandLaw.of_execWithin hy hb
  have hCount := law.program_count law.atDepth_zero verdict hclock RandCfg.accepts
    (by intro z _; rfl) true
  have hInit : RandCfg.Bounded w (.running ⟨0, initial left right (h + 2) mem⟩) :=
    initial_bounded mem hleft hright hmem
  unfold traceCount program
  rw [sum_replay _ _ _ _ hInit, sum_toNat_count]
  rw [pow_zero, mul_one] at hCount
  have hpure : PMF.pure value true = (value.toNat : ENNReal) := by
    cases value <;> simp [PMF.pure_apply]
  rw [hpure] at hCount
  exact_mod_cast hCount

end Cslib.Circuits.Arithmetic.ParseTable.NativeColumnSingleton

end

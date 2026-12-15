/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagramEvaluator
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyTraceCount

/-!
# The larger-clock coefficient through the closed memory butterfly

The physical memory-check tensor is instantiated at each register history of the
actual 115-register coefficient program. A single choice of lane and bucket sizes
covers every history. Summing over public slots gives the diagram coefficient.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords

/-- The linker and verifier banks fit for any endpoint image that ends in the record area. -/
theorem diagramImage.start_bounded {w s n k p links : ℕ}
    (endpoint : Fin links × Fin 2 → Slot p n) (literal : Slot p n → Bool)
    (ν : Param (n * 2) s n →₀ ℕ) (hsep : 4 * links ≤ p * k * 6)
    (hf : Fits w (NativeVerifier.space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2))
    (hq : ∀ a, Fits w (ν a)) :
    (start w s n k p links 0 (diagramImage w k endpoint literal ν)).Bounded w := by
  have hc : Fits w (NativeVerifier.space s n k p) := hf.of_le (by omega)
  have hn : Fits w n := hf.of_le (by omega)
  have hp : Fits w p := hf.of_le (by omega)
  have hstride : Fits w (6 * (k + 1)) := hf.of_le (by omega)
  exact NativeLinked.start_bounded ν _ 0 links hp hc hstride hn hq
    (diagramImage.fits w k endpoint literal ν hp hn hc hstride hq) ((Nat.zero_add _).le.trans hsep)

/-- The full 115-register state for a diagram fits the prescribed larger word width. -/
theorem diagram_start_bounded {w s n p links : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (hnpos : 0 < n)
    (hf : Fits w (NativeVerifier.space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a)) :
    (start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)).Bounded w :=
  diagramImage.start_bounded D.endpoint D.literal ν (endpoint_tape_le D hnpos) hf hq

/-- Exact coefficient identity for the actual program, with closed degree-four memory
networks and the native local transition generator. The physical table shape is chosen
before the random choices. -/
theorem coeff_eq_butterfly_sum {w s n p links high low : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (hn : 0 < n) (hh : 0 < high)
    (hf : Fits w (NativeVerifier.space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a))
    (clock : ℕ) (ht : pathTicks w s n (2 * n - 1) p links ≤ clock)
    (capacity : clock ≤ 2 ^ (high + low)) :
    let x := start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)
    (wiringPolynomial s (word D)).coeff ν =
      ((∑ xs : Fin clock → Slot w, Butterfly.Memory.pathWeight high low w clock
        (Butterfly.Memory.ordinary program) ⟨0, x.regs⟩ x.mem
        Butterfly.Memory.accepts xs : ℕ) : ℤ) := by
  intro x
  rw [coeff_eq_diagram_count D ν hn hf hq clock ht]
  apply congrArg Nat.cast
  unfold traceCount
  apply Finset.sum_congr rfl
  intro xs _
  rw [Butterfly.Memory.ordinary_path hh w clock program x xs capacity
    (diagram_start_bounded D ν hn hf hq)]
  cases replay w program clock xs (.running ⟨0, x⟩) with
  | none => rfl
  | some y => cases h : y.accepts <;> simp [h]

/-- Allocate the row bits remaining above the bucket, with one cursor even for a short clock. -/
def laneBits (clock low : ℕ) := max 1 (Nat.clog 2 clock - low)

/-- The lane/offset split covers the full clock. Rounding uses at most twice the larger
of the actual clock and one bucket. -/
theorem capacity_laneBits (clock low : ℕ) :
    clock ≤ 2 ^ (laneBits clock low + low) ∧
      2 ^ (laneBits clock low + low) ≤ 2 * max clock (2 ^ low) := by
  have cover := Nat.le_pow_clog (b := 2) (by decide) clock
  constructor
  · refine cover.trans (Nat.pow_le_pow_right (by decide) ?_)
    unfold laneBits
    omega
  · by_cases hs : Nat.clog 2 clock ≤ low
    · rw [laneBits, Nat.sub_eq_zero_of_le hs]
      simp only [pow_add]
      exact Nat.mul_le_mul_left _ (le_max_right ..)
    · have he : laneBits clock low + low = Nat.clog 2 clock := by unfold laneBits; omega
      rw [he]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.clog 2 clock ≠ 0 by omega)
      have hlt : 2 ^ j < clock := (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).mp (by omega)
      rw [hj, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left 2 (hlt.le.trans (le_max_left ..))

open Filter Real in
/-- At the prescribed larger clock one physical memory-sorter shape covers every
processor diagram in the reservation and every degree-bounded coefficient query.
The bucket width may be chosen as a function of the input size. -/
theorem exists_border_butterfly_coefficient {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let clock := U - aux (s + n + w)
          ∀ low, ∀ p ≤ R * processors w, ∀ {links : ℕ} (D : Diagram p n links)
            (ν : Param (n * 2) s n →₀ ℕ), (∀ a, ν a ≤ p * (2 * n - 1)) →
              let x := start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)
              (wiringPolynomial s (word D)).coeff ν =
                ((∑ xs : Fin clock → Slot w, Butterfly.Memory.pathWeight (laneBits U low) low w
                  clock (Butterfly.Memory.ordinary program) ⟨0, x.regs⟩ x.mem
                  Butterfly.Memory.accepts xs : ℕ) : ℤ) := by
  obtain ⟨ρ, hr, hb', H⟩ := exists_linked_large_clock hb processors hp
  refine ⟨ρ, hr, hb', fun σ hσ hσ' aux haux => ?_⟩
  filter_upwards [H σ hσ hσ' aux haux, eventually_ge_atTop 1] with n H hn
  dsimp only
  intro low p hp' links D ν hq
  obtain ⟨ht, hf⟩ := H p hp' D
  apply coeff_eq_butterfly_sum D ν hn (by unfold laneBits; omega) hf
    (fun i => hf.of_le ((hq i).trans (by omega))) _ (by omega)
  exact (Nat.sub_le _ _).trans (capacity_laneBits _ low).1

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagramEvaluator
public import CslibFrontier.Computability.WordRAM.Trace.PublicWordBounds
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# The actual short-clock graph and the larger coefficient clock

The Section 14 checker graph and private payload chunks fit the same processor reservation
used by the matching and parse-record evaluator. The compiler's fixed polynomial gate cost
is absorbed with the actual border word width. Program and advice lengths are charged to
the polynomial description budget.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 14, 16 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open WordRAM WordRAM.RegisterTrace.Compiler PublicCount PublicControl PublicWiring LinkerWords
open WordRAM.RegisterTrace WordRAM.RegisterTrace.Jobs Filter Real

/-- The actual allocation of every allowed shorter-clock program and the native
coefficient identity for all diagrams on those processor words. -/
abbrev GraphCoefficientReservation (b ρ : ℝ)
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family) :
    Prop :=
  ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ desc aux : ℕ → ℕ,
      PolynomiallyBounded desc → PolynomiallyBounded aux → ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
        let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
        let M := s + n + w
        let small := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
        let large := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
        ∀ r ≤ w, ∀ (prog : List (Instruction .exact r)) (reg : Registers r)
          (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))), Fits w reg.pc →
          prog.length + advice.length ≤ desc M → ∀ t ≤ small,
            let g := graphCircuit emit addr sel cmp family alu w prog t reg advice
            let p := packedProcessorCount g w n t
            p ≤ R ∧ ∀ {links : ℕ} (D : Diagram p n links),
              ∀ ν : Param (n * 2) s n →₀ ℕ, (∀ a, ν a ≤ p * (2 * n - 1)) →
                (wiringPolynomial s (word D)).coeff ν =
                  (traceCount w s n (2 * n - 1) p links 0 (large - aux M)
                    (diagramInput w (2 * n - 1) D ν) true : ℤ)

/-- The actual allocation of a shorter-clock trace fits in the reservation. Every matching
on those processor words admits exact coefficient extraction at the larger clock. -/
theorem exists_graph_coefficient_reservation_below {b limit : ℝ} (hb : 0 < b)
    (hb' : b < 1) (hlimit : 0 < limit)
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min b limit ∧
      GraphCoefficientReservation b ρ emit addr sel cmp family alu := by
  obtain ⟨Q, volume⟩ := exists_publicAllocation_word emit addr sel cmp family alu
  obtain ⟨ρ, hρ, hρb, H⟩ := exists_short_volume_evaluator_below hb hlimit (fun x => Q.eval x)
    (by fun_prop) 49
  refine ⟨ρ, hρ, hρb, fun σ hσ hσρ desc aux hd ha => ?_⟩
  filter_upwards [H σ hσ hσρ aux ha, eventually_short_rows_le hb' hσ hσρ
    ((hρb.trans_le (min_le_left ..)).trans hb').le hd, eventually_ge_atTop 4096] with n H rows hn
  intro R w s M small large r hr prog reg advice hpc hdesc t ht
  have hnX := Nat.le_mul_of_pos_right n (show 0 < R from Nat.two_pow_pos _)
  obtain ⟨h40, _, _, hbits⟩ := NativeVerifier.border_word_estimates (hn.trans hnX)
  have hFit : Fits w (n * R) := hbits.of_le
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hsmall : Fits w small := hFit.of_le (NativeVerifier.short_clock_le (by omega) hb.le)
  change ∀ t ≤ small, t + desc M + 1 ≤ 2 * small at rows
  have hds := rows small le_rfl
  have hw : 0 < w := lt_of_lt_of_le (by decide) h40
  have v := volume w prog t reg advice (desc M) n hw ((by decide : 24 ≤ 4096).trans hn) hr hpc
    (hsmall.of_le ht) (hsmall.of_le (by omega)) (hsmall.of_le (by omega)) hdesc
  exact H _ (rows t ht) v

/-- The joint processor and coefficient reservation for the actual shorter-clock graph. -/
theorem exists_graph_coefficient_reservation {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧ GraphCoefficientReservation b ρ emit addr sel cmp family alu := by
  simpa only [min_self] using exists_graph_coefficient_reservation_below hb hb' hb
    emit addr sel cmp family alu

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

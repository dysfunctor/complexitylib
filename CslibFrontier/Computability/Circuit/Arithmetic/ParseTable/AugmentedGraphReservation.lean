/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorIssueClock
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedGraphVolume
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterBounds
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicSlotTape
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Reservation for the graph that physically writes and reads private jobs

The augmented graph runs a second clock for the stream writer. Its larger row count,
scratch addresses and all live private output processors fit at the actual hardware
word width. The same reservation exponent works for coefficient extraction and may
be selected below the threshold for the compressed public issue cost.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 14 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open WordRAM WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler Jobs
open PublicCount PublicControl PublicWiring LinkerWords Filter Real

private theorem fits_writer_at_border {r W n t X : ℕ}
    (hw : W ≤ 20 * X) (hbits : Fits W (2048 * X ^ 2)) (hX : 4096 ≤ X)
    (hr : r ≤ W) (hn : n ≤ X) (ht : t ≤ X) :
    WriterFits r W n t ∧ ∀ {length advice prog : ℕ}, length + advice + prog ≤ X →
      Fits W (augmentedRows W n t length advice prog) := by
  have hn' : n / 8 ≤ X := (Nat.div_le_self n 8).trans hn
  have hwt := Nat.mul_le_mul hw ht
  have htn := Nat.mul_le_mul ht hn'
  have hrt := Nat.mul_le_mul ht (hr.trans hw)
  have hx : X ≤ X * X := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · apply hbits.of_le ((writer_address_le r W n t).trans ?_)
    unfold writerBase writerInput commandSource
    simp only [EventOutput.outputWidth, EventOutput.probeWidth, Nat.mul_one, Nat.zero_add]
    nlinarith only [hwt, htn, hrt, ht, hn', hw, hx, Nat.mul_self_le_mul_self hX]
  · intro length advice prog hd
    apply hbits.of_le ((augmentedRows_le W n t length advice prog).trans ?_)
    nlinarith only [hwt, ht, hn', hd, hx, Nat.mul_self_le_mul_self hX]

/-- The actual writer graph's addresses, physical processor count and coefficient
evaluation at the border clocks. The writer addresses are fixed before the program and
advice, and the row and processor bounds hold uniformly over descriptions within budget. -/
abbrev AugmentedGraphReservation (b ρ : ℝ) (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ desc aux : ℕ → ℕ,
      PolynomiallyBounded desc → PolynomiallyBounded aux → ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let W := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
        let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
        let M := s + n + W
        let small := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
        let large := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
        40 ≤ W ∧ Fits W writerOperandBound ∧ Fits W (n * R) ∧
        ∀ w, w + 1 = W → ∀ r ≤ W, ∀ t ≤ small,
          ∃ fit : WriterFits r (w + 1) n t,
            ∀ (prog : List (Instruction .exact r)) (reg : Registers r)
              (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23),
              Fits W reg.pc → prog.length + advice.length ≤ desc M →
              let g := augmentedGraphCircuit emit addr sel cmp family alu w n t prog reg
                advice dst fit
              let p := packedProcessorCount g (w + 1) n t
              Fits (w + 1) (augmentedRows (w + 1) n t prog.length advice.length
                (writerInstructions dst).length) ∧
              p ≤ R ∧ ∀ {links : ℕ} (D : Diagram p n links),
                ∀ ν : Param (n * 2) s n →₀ ℕ, (∀ a, ν a ≤ p * (2 * n - 1)) →
                  (wiringPolynomial s (word D)).coeff ν =
                    (traceCount W s n (2 * n - 1) p links 0 (large - aux M)
                      (diagramInput W (2 * n - 1) D ν) true : ℤ)

/-- At one reservation exponent the physically augmented checker graph, including its
stream writer and fixed read pins, fits in the processor array. The writer workspace and
both sorting clocks fit the actual word width; any matching diagram on those words
admits the native larger-clock coefficient count. -/
theorem exists_augmented_reservation_below {b limit : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hlimit : 0 < limit) (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min b limit ∧
      AugmentedGraphReservation b ρ emit addr sel cmp family alu := by
  obtain ⟨Q, vol⟩ := exists_augmentedAllocation_word emit addr sel cmp family alu
  let cost (w : ℕ) := (34 * w + 114) * Q.eval w
  obtain ⟨ρ, hρ, hρb, H⟩ := exists_short_volume_evaluator_below hb hlimit cost
    (by dsimp [cost]; fun_prop) 49
  refine ⟨ρ, hρ, hρb, fun σ hσ hσρ desc aux hd ha => ?_⟩
  let writerLength := ∑ j : Fin 23, (writerInstructions j).length
  let budget (m : ℕ) := desc m + 11 * m + writerLength + 25 + writerOperandBound
  have hbudget : PolynomiallyBounded budget := by dsimp [budget]; fun_prop
  filter_upwards [H σ hσ hσρ aux ha, eventually_short_rows_le hb' hσ hσρ
    ((hρb.trans_le (min_le_left ..)).trans hb').le hbudget,
    eventually_ge_atTop 4096] with n H rows hn
  intro R W s M small large
  let X := n * R
  have hnX : n ≤ X := Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)
  have hX := hn.trans hnX
  obtain ⟨hforty, hw, _, hbits⟩ := NativeVerifier.border_word_estimates hX
  change ∀ t ≤ small, t + budget M + 1 ≤ 2 * small at rows
  have hsmall : small ≤ X := NativeVerifier.short_clock_le (by omega) hb.le
  have hbase : budget M ≤ X := by have := rows small le_rfl; omega
  have harg : n ≤ M := by dsimp [M]; omega
  have hconst : writerOperandBound ≤ X := by unfold budget at hbase; omega
  have hXfit : Fits W X := hbits.of_le
    ((Nat.le_self_pow (by decide : 2 ≠ 0) X).trans (Nat.le_mul_of_pos_left _ (by decide)))
  refine ⟨hforty, hXfit.of_le hconst, hXfit, ?_⟩
  intro w hwsize r hr t ht
  obtain ⟨fit, hrows⟩ := fits_writer_at_border (W := W) hw hbits hX hr hnX (ht.trans hsmall)
  have hactual : WriterFits r (w + 1) n t := hwsize ▸ fit
  refine ⟨hactual, ?_⟩
  intro prog reg advice dst hpc hdsize
  have hlen : (writerInstructions dst).length ≤ writerLength :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (writerInstructions j).length)
      (Finset.mem_univ dst)
  have hdesc : prog.length + advice.length + (writerInstructions dst).length ≤ X := by
    unfold budget at hbase
    omega
  let g := augmentedGraphCircuit emit addr sel cmp family alu w n t prog reg advice dst hactual
  let p := packedProcessorCount g (w + 1) n t
  rw [← hwsize] at hrows
  have hrow := hrows hdesc
  have v := vol w n t prog reg advice dst hactual (by omega) (hwsize ▸ hr)
    (hwsize ▸ hforty) (hwsize ▸ hpc) hrow
  let charge (u : ℕ) := ((34 * u + 114) * t + 11 * (n / 8) + prog.length + advice.length +
    (writerInstructions dst).length + 25) * Q.eval u + 49 * n
  change p * n ≤ charge (w + 1) at v
  rw [hwsize] at v
  dsimp only [charge] at v
  have hf : 11 * (n / 8) + prog.length + advice.length + (writerInstructions dst).length + 25 ≤
      budget M := by
    have he₁ := Nat.mul_le_mul_left 11 ((Nat.div_le_self n 8).trans harg)
    unfold budget
    omega
  have hcharge : p * n ≤ (t + budget M + 1) * cost W + 49 * n := by
    apply v.trans
    apply Nat.add_le_add_right
    unfold cost
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have hm := Nat.le_mul_of_pos_right (budget M) (show 0 < 34 * W + 114 by omega)
    nlinarith only [hf, hm]
  exact ⟨hrow, H _ (rows t ht) hcharge⟩

/-- With the same parameters that realize the physical writer-graph allocation and the
larger-clock coefficient computation, the stated public cost of issuing compressed jobs
fits an arbitrarily small fraction of the shorter clock. -/
theorem exists_augmented_and_issue_clocks {b a z : ℝ} (hb : 0 < b) (hb' : b < 1)
    (ha : 2 * b < 3 * a / 4) (hz : 2 * b < z) (cost : ℕ → ℕ)
    (hcost : PolynomiallyBounded cost) (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧ AugmentedGraphReservation b ρ emit addr sel cmp family alu ∧
      IssueCostFits b a z ρ cost := by
  obtain ⟨η, hη, H⟩ := exists_issue_cost_threshold hb hb' ha hz hcost
  obtain ⟨ρ, hρ, hsmall, hg⟩ := exists_augmented_reservation_below hb hb' hη
    emit addr sel cmp family alu
  exact ⟨ρ, hρ, hsmall.trans_le (min_le_left ..), hg, H ρ hρ (hsmall.trans_le (min_le_right ..))⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

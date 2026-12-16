/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyDiagramAdvice
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ButterflyCoefficient

/-!
# A fixed closed network for the larger-clock coefficient

The 115-register matching verifier supplies the instructions and initial registers.
Literal writes initialize the diagram memory. All later registers, probes, public
choices and comparator labels are summed inside the same fixed cyclic network.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords Butterfly

/-- One constant bounds all decoded data operands of the fixed coefficient verifier. -/
def operandBound : ℕ :=
  ((Memory.ordinary program).map fun i => let f := fields (some i)
    max f.first (max f.second f.third)).sum

private theorem operands_fit {w : ℕ} (hw : Fits w operandBound) (pc : ℕ) :
    let f := fields (Memory.ordinary program)[pc]?
    Fits w f.first ∧ Fits w f.second ∧ Fits w f.third := by
  dsimp only
  cases hi : (Memory.ordinary program)[pc]? with
  | none => simp [fields, Fits]
  | some i =>
    let f := fields (some i)
    have le : max f.first (max f.second f.third) ≤ operandBound := by
      apply List.le_sum_of_mem
      exact List.mem_map.mpr ⟨i, List.mem_of_getElem? hi, rfl⟩
    have bound := hw.of_le le
    exact ⟨bound.of_le (le_max_left ..), bound.of_le ((le_max_left ..).trans (le_max_right ..)),
      bound.of_le ((le_max_right ..).trans (le_max_right ..))⟩

/-- Only a halted output equal to one contributes to the coefficient. -/
def accepted : Result 115 → ℕ
  | .halt v => (decide (v = 1)).toNat
  | _ => 0

/-- The literal image, machine registers and terminal predicate for the physical
network of one matching-diagram coefficient. The instruction table is fixed. -/
noncomputable def fixedNetwork {w s n p links high low : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (clock : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cap : advice.length + clock ≤ 2 ^ (high + low)) :=
  let x := start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)
  let s₀ : Registers 115 := ⟨0, x.regs⟩
  let row := PublicBuses.initialRow (RowAdjacency.busWidth 115 w 0 clock) s₀
  Clock.physicalNetwork (Clock.literals high low clock advice) (Clock.length_literals advice cap)
    (Classical.choice RowAdjacency.exists_family) (Classical.choice PublicControl.exists_family)
    (Classical.choice ExactArithmetic.exists_family) (Memory.ordinary program) row accepted

/-- The unrestricted contraction of the physical network is exactly the diagram
coefficient at any covering grid and sufficient native clock. -/
theorem coeff_eq_fixedNetwork {w s n p links high low : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (hn : 0 < n) (hh : 0 < high) (hop : Fits w operandBound)
    (hf : Fits w (NativeVerifier.space s n (2 * n - 1) p + p * (2 * n - 1) + p +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2)) (hq : ∀ a, Fits w (ν a))
    (clock : ℕ) (ht : pathTicks w s n (2 * n - 1) p links ≤ clock)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (ha : ∀ e ∈ advice, e.1.val < 2 ^ w) (cap : advice.length + clock ≤ 2 ^ (high + low))
    (hm : Probe.adviceMemory advice =
      (start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)).mem) :
    (wiringPolynomial s (word D)).coeff ν =
      ((fixedNetwork D ν clock advice cap).contraction : ℤ) := by
  let x := start w s n (2 * n - 1) p links 0 (diagramInput w (2 * n - 1) D ν)
  let regs : Registers 115 := ⟨0, x.regs⟩
  let emit := Classical.choice EventOutput.exists_family
  let addr := Classical.choice PublicWiring.exists_address
  let sel := Classical.choice PublicWiring.exists_select
  have hb := diagram_start_bounded D ν hn hf hq
  have live : clock ≤ 2 ^ (high + low) := by omega
  rw [coeff_eq_butterfly_sum D ν hn hh hf hq clock ht live]
  apply congrArg Nat.cast
  rw [Memory.sum_native hh w clock (Memory.ordinary program) regs x.mem Memory.accepts live hb]
  unfold fixedNetwork
  rw [Clock.contraction_paths hh emit addr sel _ _ _ w _ (operands_fit hop) clock regs hb.1
    advice ha cap accepted, hm]
  have eqn : @Memory.accepts 115 = fun z => accepted z.result := by
    funext z
    cases z with
    | mk u cmds => cases u <;> rfl
  rw [eqn]

open Filter Real in
/-- A single public choice of the number of high address bits works simultaneously for all
diagrams and coefficient queries at the prescribed larger border clock. The grid has at
most four times the larger of the full clock budget and a single bucket many rows. -/
theorem exists_border_fixed_coefficient {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let clock := U - aux (s + n + w)
          ∀ low, let high := laneBits (2 * U) low
            2 ^ (high + low) ≤ 4 * max U (2 ^ low) ∧
            ∀ p ≤ R * processors w, ∀ {links : ℕ} (D : Diagram p n links)
              (ν : Param (n * 2) s n →₀ ℕ), (∀ a, ν a ≤ p * (2 * n - 1)) →
                ∃ (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
                  (cap : advice.length + clock ≤ 2 ^ (high + low)),
                  advice.length = adviceLength s n (2 * n - 1) p ∧
                  (wiringPolynomial s (word D)).coeff ν =
                    ((fixedNetwork D ν clock advice cap).contraction : ℤ) := by
  obtain ⟨ρ, hr, hρ, H⟩ := exists_linked_large_clock hb processors hp
  refine ⟨ρ, hr, hρ, fun σ hσ hσ' aux haux => ?_⟩
  filter_upwards [H σ hσ hσ' aux haux, eventually_ge_atTop (max operandBound 1)] with n H hn
  intro R w s U clock low high
  obtain ⟨hcap, hsize⟩ := capacity_laneBits (2 * U) low
  refine ⟨by dsimp [high]; omega, ?_⟩
  intro p hproc links D ν hq
  obtain ⟨ht, hf⟩ := H p hproc D
  have hnpos : 0 < n := by omega
  have hq' (i) : Fits w (ν i) := hf.of_le ((hq i).trans (by omega))
  have ticks : pathTicks w s n (2 * n - 1) p links ≤ clock := by dsimp [clock, U, R, w, s]; omega
  obtain ⟨advice, len, short, ha, hm, _⟩ := exists_diagram_advice D ν hnpos hf hq' clock low ticks
  have reach : advice.length + clock ≤ 2 ^ (high + low) := by
    dsimp [high]
    have : clock ≤ U := Nat.sub_le ..
    omega
  refine ⟨advice, reach, len, coeff_eq_fixedNetwork D ν hnpos (by unfold high laneBits; omega)
    (hf.of_le (by omega)) hf hq' clock ticks advice ha reach hm⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

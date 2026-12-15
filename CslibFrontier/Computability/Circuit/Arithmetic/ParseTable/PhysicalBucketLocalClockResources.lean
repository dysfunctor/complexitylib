/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderResources

/-!
# The private bucket at a smaller local clock

`exists_border_bucket_bounds` checks the private bucket against the ambient order `n`: its
machine runs for `n ^ 20` steps and its tapes hold `n ^ 2` cells. A local job runs the same
bucket at a smaller clock `m`, for instance `m = ⌊n ^ ε⌋`. The reservation `R`, the word width
`w` and the clock `U` stay at the ambient order, while the bucket rounding, the compressor depth
and every native budget move to the local clock:

* `low := m.log2 / 20` instead of `n.log2 / 20`, hence `h := laneBits (2 * U) low`;
* `depth := ⌈logb 2 m / divisor⌉₊` instead of `⌈logb 2 n / divisor⌉₊`;
* the ambient argument of `BorderBucketBounds` is `m`, and so are the threshold, the saving
  `m ^ (1 / divisor) ≤ 2 ^ depth` and the tape bound `m ^ (7 / 40)`.

The word width is `w ≈ 20 n ^ ρ`, so `2 * w + 17 ≤ m` and the port bound need `ρ` small with
respect to `ε`: the reservation cutoff `η` depends on `ε`.

## Main results

* `floor_rpow_localClock`: `m = ⌊n ^ ε⌋₊` is such a clock when `ε ≤ 1`.
* `BlockTables.exists_local_border_bucket_schedule`: the same for the selected compressor.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Real

/-- The floor of `n ^ ε` is a local clock: `n ^ ε ≤ ⌊n ^ ε⌋₊ + 1` and, for `ε ≤ 1`,
`⌊n ^ ε⌋₊ ≤ n`. -/
theorem floor_rpow_localClock {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    (n : ℝ) ^ ε ≤ (⌊(n : ℝ) ^ ε⌋₊ : ℝ) + 1 ∧ ⌊(n : ℝ) ^ ε⌋₊ ≤ n := by
  refine ⟨(Nat.lt_floor_add_one _).le, Nat.floor_le_of_le ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_rpow hε.ne']
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn : (1 : ℝ) ≤ n) hε1

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Filter Real Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly.NativeWeightedBucket
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

/-- **The selected compressor at a local clock with arbitrary amplification multiplier.**
Exports `depth * laneBits + low ≤ m.log2`, `((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹`, and
`B.contractionGrowth ^ (mult * depth) ≤ 2 ^ low` in addition to the local schedule. -/
theorem exists_local_border_bucket_schedule_mul {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (B : BlockTables K D) (valid : B.Valid) (threshold mult : ℕ) (hMult : 4 ≤ mult)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (divisor : ℕ), 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
        ∀ m : ℕ, (n : ℝ) ^ ε ≤ m + 1 → m ≤ n →
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h :=
            Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked.laneBits (2 * U) low
          let t := U - aux
          let k := RowAdjacency.busWidth 115 w 0 t
          let D := inputPortSize h low 115 k w
          let tape := B.contractionGrowth ^ depth * (B.kernelGrowth ^ depth * (D + 1))
          threshold ≤ m ∧ 0 < depth ∧ 2 ≤ h ∧ 2 ≤ B.degree ∧
            depth * BinaryLane.laneBits B.port 0 B.degrees + low ≤ m.log2 ∧
            (∃ suffix, B.inputLanes suffix depth = h) ∧
            B.contractionGrowth ^ (mult * depth) ≤ 2 ^ low ∧
            (m : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧
            ((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹ ∧
            (tape : ℝ) ≤ (m : ℝ) ^ (7 / 40 : ℝ) ∧
            BorderBucketBounds m R h low t k w (B.contractionGrowth ^ depth)
              (B.kernelGrowth ^ depth) := by
  obtain ⟨divisor, positiveDivisor, η, positiveη, bounds⟩ :=
    exists_local_border_bucket_bounds_mul B.contractionGrowth
      (BinaryLane.laneBits B.port 0 B.degrees) B.kernelGrowth threshold mult (le_max_right ..)
      hMult hε
  refine ⟨divisor, positiveDivisor, η, positiveη, fun ρ hρ hη => ?_⟩
  filter_upwards [bounds ρ hρ hη] with n budget
  intro R w m hm hmn low depth b hb hb' aux U h t k portWidth tape
  obtain ⟨hThreshold, positive, hLaneLog, hLanes, amplification, saving, hPort, hTape, profile⟩ :=
    budget m hm hmn b hb hb' aux
  obtain ⟨_, _, suffix, _, _, hSuffix, _, hh⟩ :=
    B.exists_butterfly_lane_suffix valid positive hLanes
  let : Nonempty D := ⟨B.slot₀⟩
  exact ⟨hThreshold, positive, hh, B.butterfly_input_degree valid, hLaneLog, ⟨suffix, hSuffix⟩,
    amplification, saving, hPort, hTape, profile⟩

/-- **The selected compressor at a local clock.** The local version of
`exists_border_bucket_schedule`: the initial butterfly, its lane suffix and the private bucket
profile at every local clock `m` with `n ^ ε ≤ m + 1` and `m ≤ n`, with the bucket rounding
`m.log2 / 20` and the compressor depth `⌈logb 2 m / divisor⌉₊`. -/
theorem exists_local_border_bucket_schedule {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (B : BlockTables K D) (valid : B.Valid) (threshold : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (divisor : ℕ), 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
        ∀ m : ℕ, (n : ℝ) ^ ε ≤ m + 1 → m ≤ n →
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h :=
            Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked.laneBits (2 * U) low
          let t := U - aux
          let k := RowAdjacency.busWidth 115 w 0 t
          let D := inputPortSize h low 115 k w
          let tape := B.contractionGrowth ^ depth * (B.kernelGrowth ^ depth * (D + 1))
          threshold ≤ m ∧ 0 < depth ∧ 2 ≤ h ∧ 2 ≤ B.degree ∧
            (∃ suffix, B.inputLanes suffix depth = h) ∧
            B.contractionGrowth ^ (4 * depth) ≤ 2 ^ low ∧
            (m : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧
            (tape : ℝ) ≤ (m : ℝ) ^ (7 / 40 : ℝ) ∧
            BorderBucketBounds m R h low t k w (B.contractionGrowth ^ depth)
              (B.kernelGrowth ^ depth) := by
  obtain ⟨divisor, hDiv, η, hη, hb⟩ :=
    exists_local_border_bucket_schedule_mul B valid threshold 4 le_rfl hε
  refine ⟨divisor, hDiv, η, hη, fun ρ hρ hρη => ?_⟩
  filter_upwards [hb ρ hρ hρη] with n hn
  intro R w m hm hmn low depth b hb0 hb1 aux U h t k portWidth tape
  obtain ⟨h1, h2, h3, h4, _, h5, h6, h7, _, h8, h9⟩ := hn m hm hmn b hb0 hb1 aux
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

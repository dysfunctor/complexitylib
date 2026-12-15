/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBorderDepth
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketIterationResources
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalRelayClock

/-!
# The private bucket at the prescribed border parameters

The public reservation and rounded clock give the native word, address and
time bounds. The common compressor amplification bounds the prepared tape at
the selected logarithmic depth.

The bounds hold for every local clock `m` with `n ^ ε ≤ m + 1` and `m ≤ n`.
Taking `ε = 1` and `m = n` gives the ambient bounds.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Filter Real Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.NativeWeightedBucket Butterfly.Chronological.Fetch

/-- The public dimensions required by the private bucket for the fixed linked
coefficient program. -/
structure BorderBucketBounds (n R h low t k w recordCap fieldGain : ℕ) : Prop where
  /-- A full advice reservation and the active clock fit the grid. -/
  advice : R + t ≤ 2 ^ (h + low)
  /-- Ambient order for the frame preparation estimates. -/
  ambient : 16 ≤ n
  /-- The port buffers and cursor temporaries fit the public word. -/
  geometry : Fits w (8 * inputPortSize h low 115 k w + 2 * (h + low))
  /-- The physical clock index is at most one bit wider than the public word. -/
  clockWidth : h + low ≤ w + 1
  /-- The physical row bus uses at most five extra bits. -/
  busWidth : k ≤ w + 5
  /-- The expanded entry header fits. -/
  inputBase_le : inputBase ≤ 2 ^ w
  /-- The processor register arity fits. -/
  arity : 117 ≤ 2 ^ w
  /-- The serialized instruction array fits. -/
  programLength : 4 * (Memory.ordinary program).length ≤ 2 ^ w
  /-- Every opcode and operand fits the private word. -/
  opcodes : ∀ ins ∈ Memory.ordinary program, FitsFields (2 * w + 16) (fields (some ins))
  /-- The expanded header, ports, clipped advice and code fit the native budget. -/
  cells : inputBase + 6 * inputPortSize h low 115 k w +
      4 * (Memory.ordinary program).length ≤ n ^ 2
  /-- The uniform bucket verification clock fits the native budget. -/
  ticks : 3878 + 3000 * (117 * inputPortSize h low 115 k w) ≤ n ^ 2
  /-- The private word width plus one bit is at most the ambient order. -/
  wordWidth : 2 * w + 17 ≤ n
  /-- All the selected records fit in the shared history tape. -/
  history : recordCap * (fieldGain * (inputPortSize h low 115 k w + 1)) ≤ n ^ 2

/-- A large ambient power bounds the local clock from below. -/
private theorem rpow_half_le_localClock {ε : ℝ} {n m : ℕ} (large : 2 ≤ (n : ℝ) ^ (ε / 2))
    (hm : (n : ℝ) ^ ε ≤ m + 1) : (n : ℝ) ^ (ε / 2) ≤ m := by
  have hsq : (n : ℝ) ^ ε = ((n : ℝ) ^ (ε / 2)) ^ 2 := by
    rw [← rpow_two, ← rpow_mul (Nat.cast_nonneg n)]
    ring_nf
  nlinarith

/-- **Bucket bounds at a local clock with arbitrary amplification multiplier.** Fix `mult ≥ 4`
and `ε > 0`. Exports the same local-clock bucket profile as `exists_local_border_bucket_bounds`
together with `depth * lanes + low ≤ m.log2`, `amplification ^ (mult * depth) ≤ 2 ^ low`, and
`((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹`. -/
theorem exists_local_border_bucket_bounds_mul (amplification lanes kernelGain threshold mult : ℕ)
    (hKernel : kernelGain ≤ amplification) (hMult : 4 ≤ mult) {ε : ℝ} (hε : 0 < ε) :
    ∃ (divisor : ℕ), 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
        ∀ m : ℕ, (n : ℝ) ^ ε ≤ m + 1 → m ≤ n →
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h := laneBits (2 * U) low
          let t := U - aux
          let k := RowAdjacency.busWidth 115 w 0 t
          let D := inputPortSize h low 115 k w
          let tape := amplification ^ depth * (kernelGain ^ depth * (D + 1))
          threshold ≤ m ∧ 0 < depth ∧ depth * lanes + low ≤ m.log2 ∧ depth * lanes ≤ h ∧
            amplification ^ (mult * depth) ≤ 2 ^ low ∧
            (m : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧
            ((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹ ∧
            (tape : ℝ) ≤ (m : ℝ) ^ (7 / 40 : ℝ) ∧
            BorderBucketBounds m R h low t k w (amplification ^ depth) (kernelGain ^ depth) := by
  let p := Memory.ordinary program
  obtain ⟨divisor, positiveDivisor, depthBound⟩ :=
    exists_border_compressor_depth_mul amplification lanes mult (by omega)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (depthBound.and
    (eventually_ge_atTop (max threshold (max 355000 (1937 + 4 * p.length)))))
  obtain ⟨η₁, hη₁, portCost⟩ := exists_word_cost_threshold (b := 3 * ε / 80) (by positivity)
    (cost := fun w => 16448 * (w + 6) ^ 3 * (w + 1)) (by fun_prop)
  obtain ⟨η₂, hη₂, wordCost⟩ := exists_word_cost_threshold (b := ε / 2) (by positivity)
    (cost := fun w => 2 * w + 17) (by fun_prop)
  refine ⟨divisor, positiveDivisor, min η₁ η₂, lt_min hη₁ hη₂, fun ρ hρ hη => ?_⟩
  have grows : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [portCost ρ hρ (hη.trans_le (min_le_left ..)),
    wordCost ρ hρ (hη.trans_le (min_le_right ..)),
    grows.eventually_ge_atTop (max 2 (M₀ : ℝ)), eventually_ge_atTop (2 ^ 115 : ℕ),
    eventually_ge_atTop (4 * p.length), eventually_ge_atTop operandBound] with
    n hPortCost hWordCost hLarge hn hProgram hOperand
  intro R w m hm hmn low depth b hb hb' aux U h t k D tape
  have hxm := rpow_half_le_localClock ((le_max_left ..).trans hLarge) hm
  have hmM : M₀ ≤ m := by exact_mod_cast ((le_max_right ..).trans hLarge).trans hxm
  obtain ⟨⟨hDepth, hAmplification, hLanes, hSaving⟩, hmBig⟩ := hM₀ m hmM
  have hThreshold : threshold ≤ m := (le_max_left ..).trans hmBig
  have hm355 : 355000 ≤ m := ((le_max_left ..).trans (le_max_right ..)).trans hmBig
  have hmTable : 1937 + 4 * p.length ≤ m :=
    ((le_max_right ..).trans (le_max_right ..)).trans hmBig
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn1 : 1 ≤ n := by omega
  have hR : 0 < R := Nat.two_pow_pos _
  have hnPow : (n : ℝ) ≤ (n : ℝ) ^ (1 + b) := calc
    _ = (n : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  have hnU : n ≤ U := by
    exact_mod_cast (hnPow.trans (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hR : (1 : ℝ) ≤ R))).trans (Nat.le_ceil _)
  have hRU : R ≤ U := by
    exact_mod_cast (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ R)
      ((by exact_mod_cast hn1 : (1 : ℝ) ≤ n).trans hnPow)).trans (Nat.le_ceil _)
  have capacity : 2 * U ≤ 2 ^ (h + low) := (capacity_laneBits (2 * U) low).1
  have hLaneFit : depth * lanes ≤ h := by
    have hLog : m.log2 ≤ h + low := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le (by omega)).trans
        (hmn.trans (hnU.trans ((by omega : U ≤ 2 * U).trans capacity))))
    change depth * lanes + low ≤ m.log2 at hLanes
    omega
  obtain ⟨hWord, hFit, hs, hl, _⟩ := border_grid_bounds hb hb' hn hR
  have hLow : low ≤ n.log2 / 20 := by
    apply Nat.div_le_div_right
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hmn
  have hsLow : 2 ^ low ≤ U := (Nat.pow_le_pow_right (by decide) hLow).trans hs
  have hlLow : 2 * low ≤ w := by omega
  have hLog : Nat.clog 2 (2 * U) ≤ w + 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by
    rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right 2 hFit.le)
  have hClockWidth : h + low ≤ w + 1 := by dsimp only [h, laneBits]; omega
  have hPortBound := (physical_dimensions hWord hFit hsLow (Nat.sub_le U aux)).2
  have hPortEq : Fintype.card (Clock.Port h low 115 k w) = D := clock_slot_count ..
  have hD : D ≤ 256 * 2 ^ low * (w + 6) ^ 3 := hPortEq ▸ hPortBound
  have hGeometry : Fits w (8 * D + 2 * (h + low)) := buffers_fit hWord hlLow hClockWidth hD
  have hCostLocal : ((16448 * (w + 6) ^ 3 * (w + 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ (3 / 40 : ℝ) := by
    refine hPortCost.trans (le_of_eq_of_le ?_ (rpow_le_rpow (by positivity) hxm
      (by norm_num : (0 : ℝ) ≤ 3 / 40)))
    rw [← rpow_mul (Nat.cast_nonneg n)]
    ring_nf
  have hPortNat : D + 1 ≤ 2 ^ low * (16448 * (w + 6) ^ 3 * (w + 1)) := by
    have hA : 1 ≤ 2 ^ low * (w + 6) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc
      D + 1 ≤ 257 * (2 ^ low * (w + 6) ^ 3) := by rw [Nat.mul_assoc] at hD; omega
      _ ≤ 16448 * (2 ^ low * (w + 6) ^ 3) * (w + 1) :=
        (Nat.mul_le_mul_right _ (by decide : 257 ≤ 16448)).trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
      _ = _ := by ring
  have hPort : ((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹ := calc
    _ ≤ ((2 ^ low : ℕ) : ℝ) * ((16448 * (w + 6) ^ 3 * (w + 1) : ℕ) : ℝ) := by
      exact_mod_cast hPortNat
    _ ≤ (m : ℝ) ^ (20 : ℝ)⁻¹ * (m : ℝ) ^ (3 / 40 : ℝ) :=
      mul_le_mul (bucket_le_rpow (by omega)) hCostLocal (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add hmR]; norm_num
  have hRoot : (m : ℝ) ^ (8 : ℝ)⁻¹ ≤ m := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ m by exact_mod_cast hm1) (by norm_num : (8 : ℝ)⁻¹ ≤ 1)
  have hDm : D + 1 ≤ m := by exact_mod_cast hPort.trans hRoot
  have hWordWidth : 2 * w + 17 ≤ m := by
    have hw := hWordCost
    change ((2 * w + 17 : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 2) at hw
    exact_mod_cast hw.trans hxm
  have hTape : tape ≤ 2 ^ low * (D + 1) := by
    change amplification ^ depth * (kernelGain ^ depth * (D + 1)) ≤ _
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    calc
      amplification ^ depth * kernelGain ^ depth ≤ amplification ^ depth * amplification ^ depth :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKernel _)
      _ = amplification ^ (depth + depth) := (pow_add ..).symm
      _ ≤ amplification ^ (mult * depth) := by
        by_cases hZero : amplification = 0
        · rw [hZero, zero_pow (by omega : depth + depth ≠ 0)]
          exact Nat.zero_le _
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hZero)
            (by nlinarith)
      _ ≤ _ := hAmplification
  have hTapeReal : (tape : ℝ) ≤ (m : ℝ) ^ (7 / 40 : ℝ) := calc
    _ ≤ ((2 ^ low : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hTape
    _ ≤ (m : ℝ) ^ (20 : ℝ)⁻¹ * (m : ℝ) ^ (8 : ℝ)⁻¹ :=
      mul_le_mul (bucket_le_rpow (by omega)) hPort (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add hmR]; norm_num
  have hTapeBudget : tape ≤ m ^ 2 := by
    have leTwo : (m : ℝ) ^ (7 / 40 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
    exact_mod_cast hTapeReal.trans leTwo
  have hnFit : n < 2 ^ w := hnU.trans_lt hFit
  have hSquare : 355000 * m ≤ m ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ hm355
  refine ⟨hThreshold, hDepth, hLanes, hLaneFit, hAmplification, hSaving, hPort, hTapeReal,
    ⟨(by omega : R + t ≤ 2 * U).trans capacity, by omega, hGeometry, hClockWidth, ?_,
      ?_, ?_, hProgram.trans hnFit.le, ?_, ?_, ?_, hWordWidth, hTapeBudget⟩⟩
  · exact PublicCount.busWidth_le_word 115 w 0 t hWord (fits_zero _) (hFit.of_le (Nat.sub_le ..))
  · exact (by decide : inputBase ≤ 2 ^ 115).trans (Nat.pow_le_pow_right (by decide) hWord)
  · exact (by decide : 117 ≤ 2 ^ 115).trans (Nat.pow_le_pow_right (by decide) hWord)
  · exact fixedInstructionFields_fit (by omega)
      ((show Fits w operandBound from hOperand.trans_lt hnFit).mono (by omega))
  · change 1937 + 6 * D + 4 * p.length ≤ m ^ 2
    omega
  · omega

/-- **Bucket bounds at a local clock.** Fix `ε > 0`. For every small reservation exponent `ρ`
and every large `n`, every local clock `m` with `n ^ ε ≤ m + 1` and `m ≤ n` carries the bucket
profile `BorderBucketBounds m R h low t k w` with `low = m.log2 / 20` and the compressor depth
`⌈logb 2 m / divisor⌉₊`. The reservation `R`, word width `w` and clock `U` are those of `n`. -/
theorem exists_local_border_bucket_bounds (amplification lanes kernelGain threshold : ℕ)
    (hKernel : kernelGain ≤ amplification) {ε : ℝ} (hε : 0 < ε) :
    ∃ (divisor : ℕ), 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
        ∀ m : ℕ, (n : ℝ) ^ ε ≤ m + 1 → m ≤ n →
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h := laneBits (2 * U) low
          let t := U - aux
          let k := RowAdjacency.busWidth 115 w 0 t
          let D := inputPortSize h low 115 k w
          let tape := amplification ^ depth * (kernelGain ^ depth * (D + 1))
          threshold ≤ m ∧ 0 < depth ∧ depth * lanes ≤ h ∧
            amplification ^ (4 * depth) ≤ 2 ^ low ∧
            (m : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧
            (tape : ℝ) ≤ (m : ℝ) ^ (7 / 40 : ℝ) ∧
            BorderBucketBounds m R h low t k w (amplification ^ depth) (kernelGain ^ depth) := by
  obtain ⟨divisor, hDiv, η, hη, hb⟩ :=
    exists_local_border_bucket_bounds_mul amplification lanes kernelGain threshold 4 hKernel
      le_rfl hε
  refine ⟨divisor, hDiv, η, hη, fun ρ hρ hρη => ?_⟩
  filter_upwards [hb ρ hρ hρη] with n hn
  intro R w m hm hmn low depth b hb0 hb1 aux U h t k D tape
  obtain ⟨h1, h2, _, h3, h4, h5, _, h6, h7⟩ := hn m hm hmn b hb0 hb1 aux
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- A positive reservation threshold suffices for the public dimensions.
The fixed logarithmic depth fits the initial lane and its complete prepared
tape fits the native private budget. -/
theorem exists_border_bucket_bounds (amplification lanes kernelGain threshold : ℕ)
    (hKernel : kernelGain ≤ amplification) :
    ∃ (divisor : ℕ), 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
        let low := n.log2 / 20
        let depth := ⌈logb 2 (n : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h := laneBits (2 * U) low
          let t := U - aux
          let k := RowAdjacency.busWidth 115 w 0 t
          let D := inputPortSize h low 115 k w
          let tape := amplification ^ depth * (kernelGain ^ depth * (D + 1))
          threshold ≤ n ∧ 0 < depth ∧ depth * lanes ≤ h ∧
            amplification ^ (4 * depth) ≤ 2 ^ low ∧
            (n : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧
            (tape : ℝ) ≤ (n : ℝ) ^ (7 / 40 : ℝ) ∧
            BorderBucketBounds n R h low t k w (amplification ^ depth) (kernelGain ^ depth) := by
  obtain ⟨divisor, hDiv, η, hη, bounds⟩ :=
    exists_local_border_bucket_bounds amplification lanes kernelGain threshold hKernel
      (ε := 1) zero_lt_one
  refine ⟨divisor, hDiv, η, hη, fun ρ hρ hρη => ?_⟩
  filter_upwards [bounds ρ hρ hρη] with n hn
  exact hn n (by rw [rpow_one]; exact le_add_of_nonneg_right zero_le_one) le_rfl

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch Turing.MultiTapeTM
open SixPartyLayout.NativeMotifInput ShrinkVertexStep
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

section Machine

variable {n R h d low t k w fieldGain recordCap : ℕ} {K W E : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low))
  (start : RowAdjacency.Row 115 k)
  {src dst : E → W} {M : WidthNetwork src dst K} {place : NumberedPosition h h → W}
  {records : RecordFamily W}

local notation "nativeProgram" => Butterfly.Memory.ordinary program

local notation "sourceClock" =>
  paddedButterflyPhysicalNetwork hh hd (Clock.literals h low t advice)
    (Clock.length_literals advice cover) cmp control alu nativeProgram start
    (fun a => (BucketTerminal.haltOne a : K))

/-- Run the same fixed (n^{20}) machine on this selected occurrence and the
complete packed history. The public border profile and the actual iteration's
record count and kernel certificate supply the full resource argument. -/
theorem VerifiesPreparedBucket.run_of_border_bounds {tapes : ℕ} {Q : Type}
    {threshold : ℕ} {tm : Turing.MultiTapeTM tapes Bool Q}
    {eval : PreparedContraction sourceClock M place records.Address}
    {ports : OriginalPortRecords eval}
    (verified : VerifiesPreparedBucket hh hd cmp control alu nativeProgram advice cover start
      threshold tm eval ports)
    (profile : BorderBucketBounds n R h low t k w recordCap fieldGain)
    (hThreshold : threshold ≤ n) (bounded : eval.BoundsFieldWidths fieldGain)
    {count : ℕ} (v : W) (hidden : eval.Hidden v)
    (edgeBits : (a : E) → BitString (M.width a)) (u : {u // place u = v})
    (order : records.Address v ≃ Fin count) (hCount : count ≤ recordCap)
    (hOwner : u.val.1.val = 0) (dense : ∀ q : Fin advice.length, (advice[q]).1.val = q.val) :
    let bucket := (numberedButterflyPosition h).symm u.val
    let words := eval.oldAssignment v hidden edgeBits u
    let bits := readPaddedButterflyBits hd words
    let slots := butterflyPortSlot hd
    let key (i : Fin 4) := ports.key v u (bucketHalfSlot slots slots i)
    let layout := eval.sourceLayout v hidden edgeBits order
    let packed := layout.pack (eval.sourceWords v hidden edgeBits order)
    let read := ports.paddedBucketRead hh hd (Clock.literals h low t advice)
      (Clock.length_literals advice cover) cmp control alu nativeProgram start
      (fun a => (BucketTerminal.haltOne a : K)) v hidden edgeBits u
    let cut := eval.bucketCuts v hidden edgeBits order bucket bits key read
    let slice := Clock.bucketAdvice h low t advice bucket.2
    let fixedAt := inputFixed h low 115 k w
    let tape := inputClip h low 115 k w
    let dispatch := ProgramTape.backend (instructionArea h low 115 k w
      slice.length (nativeProgram).length)
    let zero q : Data q := ⟨fun _ => 0, fun _ => 0⟩
    let head := (initialWith dispatch bucket low t 115 k inputBase fixedAt tape advice
      (fun _ => 0) (zero 267) (zero 544) (zero 238) (zero 89)).regs
    let frame := (historyRawFrame h low head start slice nativeProgram cut, List.ofFn packed)
    let T := 3878 + serializedTicks bucket low t 115 k w advice.length
    let last := tm.runFrom (tm.initCfg (requestEncoding (2 * w + 16, T, frame))) (n ^ 20)
    (∀ i, (cut i).start = Packing.offset layout.lengths id (order (key i)) ∧
      (cut i).start + inputPortSize h low 115 k w ≤ n ^ 2) ∧
    ∃ value : ℕ, value ≤ 1 ∧ last.Halted ∧ last.output = encNat value ∧
      (value : K) = (sourceClock).tensor u.val words := by
  let D := inputPortSize h low 115 k w
  have hWords (a) : (sourceClock).width a + 1 ≤ D + 1 :=
    Nat.succ_le_succ (paddedButterflyWidth_le D a)
  exact VerifiesPreparedBucket.run_of_dimensions hh hd cmp control alu nativeProgram advice
    cover start verified v hidden edgeBits u order hOwner dense hThreshold profile.ambient
    profile.geometry profile.clockWidth profile.busWidth profile.inputBase_le profile.arity
    profile.programLength
    profile.opcodes profile.cells profile.ticks profile.wordWidth
    ((Nat.mul_le_mul_right (fieldGain * (D + 1)) hCount).trans profile.history)
    (bounded (D + 1) (Nat.succ_pos _) hWords v hidden edgeBits)

end Machine

namespace BlockTables

open Filter Real

/-- The actual selected compressor fits the prescribed initial butterfly and
all private bucket dimensions at its positive logarithmic depth. The result
applies over every coefficient field carrying a valid block. -/
theorem exists_border_bucket_schedule {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (B : BlockTables K D) (valid : B.Valid) (threshold : ℕ) :
    ∃ (divisor : ℕ), 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
        let low := n.log2 / 20
        let depth := ⌈logb 2 (n : ℝ) / (divisor : ℝ)⌉₊
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h :=
            Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked.laneBits (2 * U) low
          let t := U - aux
          let k := RowAdjacency.busWidth 115 w 0 t
          let D := inputPortSize h low 115 k w
          let tape := B.contractionGrowth ^ depth * (B.kernelGrowth ^ depth * (D + 1))
          threshold ≤ n ∧ 0 < depth ∧ 2 ≤ h ∧ 2 ≤ B.degree ∧
            (∃ suffix, B.inputLanes suffix depth = h) ∧
            B.contractionGrowth ^ (4 * depth) ≤ 2 ^ low ∧
            (n : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧
            (tape : ℝ) ≤ (n : ℝ) ^ (7 / 40 : ℝ) ∧
            BorderBucketBounds n R h low t k w (B.contractionGrowth ^ depth)
              (B.kernelGrowth ^ depth) := by
  obtain ⟨divisor, positiveDivisor, η, positiveη, bounds⟩ :=
    exists_border_bucket_bounds B.contractionGrowth
      (BinaryLane.laneBits B.port 0 B.degrees) B.kernelGrowth threshold (le_max_right ..)
  refine ⟨divisor, positiveDivisor, η, positiveη, fun ρ hρ hη => ?_⟩
  filter_upwards [bounds ρ hρ hη] with n budget
  intro R w low depth b hb hb' aux U h t k portWidth tape
  obtain ⟨hThreshold, positive, hLanes, amplification, saving, hTape, profile⟩ :=
    budget b hb hb' aux
  obtain ⟨_, _, suffix, _, _, hSuffix, _, hh⟩ :=
    B.exists_butterfly_lane_suffix valid positive hLanes
  let : Nonempty D := ⟨B.slot₀⟩
  exact ⟨hThreshold, positive, hh, B.butterfly_input_degree valid, ⟨suffix, hSuffix⟩,
    amplification, saving, hTape, profile⟩

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

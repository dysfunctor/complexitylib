/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHeader

/-!
# The private weighted coefficient verifier on the border grid

For one cursor-zero bucket, the request contains its four incident physical
port strings, the local public literals, and the fixed coefficient program.
Its execution at the prescribed private clock computes the physical local
tensor of that network.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Butterfly
open Layers Clock NativeWeightedBucket Chronological.Fetch Turing.MultiTapeTM
open Filter Real
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- A single binary private machine evaluates every weighted cursor-zero bucket
of the fixed coefficient processor at the border grid and prescribed clock.
The request stores just the four incident arc strings. Its bit assignment may
be the restriction of a larger network assignment. -/
theorem exists_border_weighted_private_machine :
    ∃ (η : ℝ), 0 < η ∧ ∃ (tapes : ℕ) (Q : Type) (_ : Finite Q)
      (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
        let low := n.log2 / 20
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h := laneBits (2 * U) low
          let t := U - aux
          let k := RowAdjacency.busWidth 115 w 0 t
          let p := Memory.ordinary program
          ∀ (v : Position h), v.1.val = 0 →
            ∀ (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
              (cover : advice.length + t ≤ 2 ^ (h + low)),
              (∀ j : Fin advice.length, (advice[j]).1.val = j.val) →
              ∀ (start : RowAdjacency.Row 115 k) (bits : Arc h → Port h low 115 k w → Bool),
                let arcs := List.ofFn (packetArc v)
                let covers : ∀ i, packetArc v i ∈ arcs :=
                  fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
                let slice := Clock.bucketAdvice h low t advice v.2
                let fixedAt := inputFixed h low 115 k w
                let tape := inputClip h low 115 k w
                let dispatch := ProgramTape.backend
                  (instructionArea h low 115 k w slice.length p.length)
                let head := (initialWith dispatch v low t 115 k inputBase fixedAt tape advice
                  (fun _ => 0) ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩
                  ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩).regs
                let frame := (programRawFrame (low := low) head v arcs covers start slice p,
                  List.ofFn (arcTape arcs bits))
                let T := 3878 + serializedTicks v low t 115 k w advice.length
                let last := tm.runFrom
                  (tm.initCfg (requestEncoding (2 * w + 16, T, frame))) (n ^ 20)
                last.Halted ∧ last.output = encNat
                  ((Clock.physicalNetwork (Clock.literals h low t advice)
                    (Clock.length_literals advice cover)
                    (Classical.choice RowAdjacency.exists_family)
                    (Classical.choice PublicControl.exists_family)
                    (Classical.choice ExactArithmetic.exists_family) p start
                      BucketTerminal.haltOne).tensor v bits) := by
  let p := Memory.ordinary program
  obtain ⟨η, hη, hProfile⟩ := exists_weighted_native_profile p.length
  obtain ⟨n₀, tapes, Q, finite, tm, hMachine⟩ := exists_weighted_private_machine
  refine ⟨η, hη, tapes, Q, finite, tm, fun ρ hρ hρη => ?_⟩
  filter_upwards [hProfile ρ hρ hρη, eventually_ge_atTop n₀,
    eventually_ge_atTop (2 ^ 115 : ℕ), eventually_ge_atTop (4 * p.length),
    eventually_ge_atTop operandBound] with n hProfile hn₀ hn hProgram hOperand
  intro R w low b hb hb' aux U h t k p v hv advice cover dense start bits
    arcs covers slice fixedAt tape dispatch head frame T last
  have hR : 0 < R := Nat.two_pow_pos _
  obtain ⟨hw, hu, _, _, hd⟩ := border_grid_bounds hb hb' hn hR
  have hnu : n ≤ U := by
    have hn' : (1 : ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n from (by decide : 1 ≤ 2 ^ 115).trans hn)
    have hR' : (1 : ℝ) ≤ (R : ℕ) := by exact_mod_cast (show 1 ≤ R from hR)
    exact_mod_cast (calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + b) := rpow_le_rpow_of_exponent_le hn' (by linarith)
      _ ≤ (R : ℝ) * (n : ℝ) ^ (1 + b) := le_mul_of_one_le_left (by positivity) hR'
      _ ≤ (U : ℝ) := Nat.le_ceil _)
  have hnFit : n < 2 ^ w := hnu.trans_lt hu
  have hk : k ≤ w + 5 :=
    PublicCount.busWidth_le_word 115 w 0 t hw (fits_zero _) (hu.of_le (Nat.sub_le ..))
  let D := inputPortSize h low 115 k w
  have hGeometry : Fits w (8 * D + 2 * (h + low)) := by
    have hFit := border_relay_words hb hb' hn hR aux
    change Fits w (8 * Fintype.card (Port h low 115 k w) + 2 * (h + low)) at hFit
    rw [clock_slot_count] at hFit
    exact hFit
  have hBase : inputBase ≤ 2 ^ w :=
    (by decide : inputBase ≤ 2 ^ 115).trans (Nat.pow_le_pow_right (by decide) hw)
  have hRegs : 115 + 2 ≤ 2 ^ w :=
    (by decide : 115 + 2 ≤ 2 ^ 115).trans (Nat.pow_le_pow_right (by decide) hw)
  have hLen : 4 * p.length ≤ 2 ^ w := le_trans hProgram hnFit.le
  have hHead : ∀ i, Fits (2 * w + 16) (head i) :=
    serialized_registers_fit v p.length advice (fun _ => 0) cover hGeometry hd hk hBase hRegs hLen
  let m := 2 * w + 16
  have hWide : Fits m (32 * 2 ^ w) := calc
    _ < 64 * 2 ^ w := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
    _ = 2 ^ (w + 6) := by rw [Nat.pow_add]; ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)
  have hCap : ∀ a ≤ w + 5, Fits m (2 ^ a) := fun _ ha => hWide.of_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans_eq (by rw [Nat.pow_add]; ring))
  have hDepth : h + low ≤ w + 1 := hd
  have hTime : Fits m (2 ^ (h + low)) :=
    hCap _ (hDepth.trans (Nat.add_le_add_left (by decide : 1 ≤ 5) w))
  have hBus : Fits m (2 ^ k) := hCap _ hk
  have hArith : Fits m (Chronological.Arithmetic.budget w) :=
    arithmetic_budget_fits_privateWidth w
  have hGeom := hGeometry.le
  have hRoom : Fits m (fixedAt + 2 * (h + low)) := hWide.of_le (by
    change inputBase + 4 * D + 2 * (h + low) ≤ _
    clear * - hGeom hBase
    omega)
  have hFrameBound : (frameWords frame).length + 1 ≤ inputBase + 6 * D + 4 * p.length :=
    programRawFrame_length_le head v arcs covers start advice p bits
  have hFrame : Fits m ((frameWords frame).length + 1) := hWide.of_le (hFrameBound.trans (by
    clear * - hGeom hBase hLen
    omega))
  have hSmall : Fits m 13 := (show Fits 4 13 by decide).mono (by dsimp only [m]; omega)
  have hR' : Fits m 117 := (show Fits 7 117 by decide).mono (by dsimp only [m]; omega)
  have hFields : ∀ ins ∈ p, FitsFields m (fields (some ins)) :=
    fixedInstructionFields_fit (by dsimp only [m]; omega)
      ((show Fits w operandBound from hOperand.trans_lt hnFit).mono (by dsimp only [m]; omega))
  obtain ⟨hTicks, hCells, hWidth⟩ := hProfile b hb hb' aux v advice.length
  have hCell : (frameWords frame).length + 1 ≤ n ^ 2 := hFrameBound.trans hCells
  have hArcs : arcs.length ≤ 4 := List.length_ofFn.le
  have hn16 : 16 ≤ n := (by decide : 16 ≤ 2 ^ 115).trans hn
  have hSetup : 4 * (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 :=
    programRawFrame_preparation_of_footprint head v arcs covers start slice p bits
      hn16 hWidth hTicks hCell hFrame hHead hFields (Or.inr hArcs)
  exact hMachine n v hv (Classical.choice RowAdjacency.exists_family)
    (Classical.choice PublicControl.exists_family) (Classical.choice ExactArithmetic.exists_family)
    p advice cover dense start arcs covers ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩
    ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩ bits
    hn₀ hRoom hFrame hHead hTime hR' (by omega) (by omega) hArith hBus hSmall hFields
    (Nat.le_of_succ_le hCell) hTicks hWidth hSetup

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

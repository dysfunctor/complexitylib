/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketClock
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalRelayClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySlotDirection
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketProgramInput
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalFetch
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalCoefficient

/-!
# Weighted-bucket dimensions on the border clock grid

The native time and packed memory profile follow from the same physical
port size as the routing verifier. Only the stored instruction table adds
to the packed memory independently of the size of a port.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Layers Clock Chronological.Fetch Turing.MultiTapeTM
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- At most one advice word belongs to each row. The packed weighted frame
therefore has at most six port widths of data, plus its header and opcode table. -/
theorem programRawFrame_length_le {h low r k w t : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r)) (bits : Arc h → Port h low r k w → Bool) :
    let slice := Clock.bucketAdvice h low t advice v.2
    let frame := (programRawFrame (low := low) head v arcs covers start slice p,
      List.ofFn (arcTape arcs bits))
    (frameWords frame).length + 1 ≤
      inputBase + 6 * inputPortSize h low r k w + 4 * p.length := by
  intro slice frame
  have hSlice : slice.length ≤ 2 ^ low := by
    change (Clock.bucketAdvice h low t advice v.2).length ≤ _
    rw [Clock.bucketAdvice_length]
    exact LiteralSlices.count_le ..
  let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let S := 2 ^ low
  let D := inputPortSize h low r k w
  have hRows : S ≤ SlotDirection.cells h low := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hPort : S * W ≤ D := Nat.mul_le_mul_right _ (hRows.trans (Nat.le_add_right _ _))
  have hFix : (r + 2) * k + (w + 1) ≤ W := by dsimp only [W, Clock.tickWidth]; omega
  have hWord : w ≤ W := (Nat.le_succ _).trans (by omega)
  have hFW : (r + 2) * k + (w + 1) ≤ D :=
    hFix.trans <| (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos low)).trans hPort
  have hClip : slice.length * w ≤ D := (Nat.mul_le_mul hSlice hWord).trans hPort
  have hLen : (frameWords frame).length + 1 =
      inputClip h low r k w + slice.length * w + 4 * p.length :=
    programRawFrame_length head v arcs covers start slice p bits
  rw [hLen]
  change inputBase + 4 * D + ((r + 2) * k + (w + 1)) + slice.length * w + 4 * p.length ≤
    inputBase + 6 * D + 4 * p.length
  omega

private theorem rawFrame_request_length_le {ports f c ext hidden m T : ℕ} (head suffix : List ℕ)
    (D : PacketRefs ports f c ext hidden) (pub : BitString ext) (guess : BitString hidden)
    (hHead : InputFits m head) (hSuffix : InputFits m suffix) :
    let frame := ({ rawFrame head D pub with claim := suffix }, List.ofFn guess)
    let cap := m + ext + hidden
    (requestEncoding (m, T, frame)).length ≤
      2 * (m + T + ext) + hidden + 2 * ((head.length + suffix.length) * (4 * cap + 2)) +
        364 * cap + 407 := by
  intro frame cap
  have len : (framedInput frame).length ≤
      2 * ext + hidden + 2 * ((head.length + suffix.length) * (4 * cap + 2)) +
        364 * cap + 405 :=
    rawFrame_encoding_length_le head suffix D pub guess hHead hSuffix
  have hTime : (encNat T).length ≤ T :=
    length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self
  simp only [requestEncoding, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- The binary request uses the actual clipped exterior bits and the supplied ordered
hidden arc words. Its numerical header and appended table contribute a separate
term. -/
theorem programRawFrame_request_length_le {h low r k w m T : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r)) (bits : Arc h → Port h low r k w → Bool)
    (hHead : InputFits m (List.ofFn head)) (hClaim : InputFits m (ProgramTape.words p)) :
    let frame := (programRawFrame (low := low) head v arcs covers start slice p,
      List.ofFn (arcTape arcs bits))
    let pub := (r + 2) * k + (w + 1) + slice.length * w
    let hidden := arcs.length * inputPortSize h low r k w
    let cap := m + pub + hidden
    (requestEncoding (m, T, frame)).length ≤
      2 * (m + T + pub) + hidden + 2 * ((1936 + 4 * p.length) * (4 * cap + 2)) +
        364 * cap + 407 := by
  simpa only [programRawFrame, List.length_ofFn, ProgramTape.words_length] using
    rawFrame_request_length_le (T := T) (List.ofFn head) (ProgramTape.words p)
      (packetRefs (ports := inputPortSize h low r k w) v arcs covers)
      (publicTape start slice) (arcTape arcs bits) hHead hClaim

/-- Packing bounds the metadata and public bits independently of the source of the four ports.
A separate bound on the hidden tape is only needed when it exceeds four port widths. -/
theorem packet_preparation_of_footprint {ports f c hidden r m n T : ℕ}
    (head : Fin 1936 → ℕ) (p : List (Jobs.Instruction .exact r))
    (D : PacketRefs ports f c (f + c) hidden) (pub : BitString (f + c)) (guess : BitString hidden) :
    let frame := ({ rawFrame (List.ofFn head) D pub with claim := ProgramTape.words p },
      List.ofFn guess)
    (frameWords frame).length + 1 = inputBase + 4 * ports + f + c + 4 * p.length →
    16 ≤ n → m + 1 ≤ n → T ≤ n ^ 2 → (frameWords frame).length + 1 ≤ n ^ 2 →
    Fits m ((frameWords frame).length + 1) → (∀ i, Fits m (head i)) →
    (∀ ins ∈ p, FitsFields m (fields (some ins))) → (hidden ≤ n ^ 2 ∨ hidden ≤ 4 * ports) →
    4 * (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 := by
  intro frame len hn hm hT hCells hEnd hRegs hFields hHidden
  unfold inputBase at len
  have hHead : InputFits m (List.ofFn head) := by
    refine ⟨hEnd.of_le ?_, fun a ha => ?_⟩
    · rw [List.length_ofFn]
      omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hRegs i
  have hClaim := ProgramTape.words_fit p (hEnd.of_le (by omega)) hFields
  let cap := m + (f + c) + hidden
  have hRequest : (requestEncoding (m, T, frame)).length ≤
      2 * (m + T + (f + c)) + hidden + 2 * ((1936 + 4 * p.length) * (4 * cap + 2)) +
        364 * cap + 407 := by
    simpa only [frame, cap, List.length_ofFn, ProgramTape.words_length] using
      rawFrame_request_length_le (T := T) (List.ofFn head) (ProgramTape.words p)
        D pub guess hHead hClaim
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ (by omega) (by decide)
  have hCap : cap ≤ 3 * n ^ 2 := by dsimp only [cap]; omega
  have hMeta : (1936 + 4 * p.length) * (4 * cap + 2) ≤ 14 * n ^ 4 := calc
    _ ≤ n ^ 2 * (14 * n ^ 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [Nat.mul_left_comm, ← Nat.pow_add]
  have h24 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
  apply request_preparation_bound frame
    (rawFrame_cost_le (List.ofFn head) (ProgramTape.words p) D pub guess) hn
  calc
    _ ≤ 2000 * n ^ 4 := by omega
    _ ≤ n ^ 12 * n ^ 4 :=
      Nat.mul_le_mul_right _ ((by decide : 2000 ≤ 16 ^ 12).trans (Nat.pow_le_pow_left hn _))
    _ = _ := by rw [← Nat.pow_add]

/-- The honest request meets the preparation budget when its packed words, clock, and
hidden tape are quadratic. With four incident arc words the hidden-tape bound follows
from the packed-word bound itself. -/
theorem programRawFrame_preparation_of_footprint {h low r k w m n T : ℕ}
    (head : Fin 1936 → ℕ) (v : Position h) (arcs : List (Arc h))
    (covers : ∀ i, packetArc v i ∈ arcs) (start : RowAdjacency.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r)) (bits : Arc h → Port h low r k w → Bool) :
    let frame := (programRawFrame (low := low) head v arcs covers start slice p,
      List.ofFn (arcTape arcs bits))
    16 ≤ n → m + 1 ≤ n → T ≤ n ^ 2 → (frameWords frame).length + 1 ≤ n ^ 2 →
    Fits m ((frameWords frame).length + 1) → (∀ i, Fits m (head i)) →
    (∀ ins ∈ p, FitsFields m (fields (some ins))) →
    (arcs.length * inputPortSize h low r k w ≤ n ^ 2 ∨ arcs.length ≤ 4) →
    4 * (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 := by
  intro frame hn hm hT hCells hEnd hRegs hFields hArcs
  exact packet_preparation_of_footprint head p
    (packetRefs (ports := inputPortSize h low r k w) v arcs covers)
    (publicTape start slice) (arcTape arcs bits)
    (programRawFrame_length head v arcs covers start slice p bits)
    hn hm hT hCells hEnd hRegs hFields (hArcs.imp_right fun h => Nat.mul_le_mul_right _ h)

/-- Twice the simulated word width and sixteen extra bits support the
exact arithmetic datapath, including all flagged overflow computations. -/
theorem arithmetic_budget_fits_privateWidth (w : ℕ) :
    Fits (2 * w + 16) (Chronological.Arithmetic.budget w) := by
  let z := 2 ^ w
  have hz : 1 ≤ z := Nat.two_pow_pos _
  have hz' : z ≤ z * z := Nat.le_mul_of_pos_left _ hz
  have hw : w ≤ z := Nat.lt_two_pow_self.le
  have hOne : 1 ≤ z * z := hz.trans hz'
  have hb : Chronological.Arithmetic.budget w ≤ 36 * (z * z) := by
    change z * z + 2 * z + w + 32 ≤ _
    omega
  calc
    _ ≤ 36 * (z * z) := hb
    _ < 2 ^ 16 * (z * z) := Nat.mul_lt_mul_of_pos_right (by decide) hOne
    _ = 2 ^ (2 * w + 16) := by
      rw [show 2 * w + 16 = w + w + 16 by omega, Nat.pow_add, Nat.pow_add]
      dsimp only [z]
      ring

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Butterfly NativeWeightedBucket
open Filter Real

/-- The actual fixed coefficient program fits whenever its global operand bound
and the five-bit opcode fit. -/
theorem fixedInstructionFields_fit {m : ℕ} (hOp : 5 ≤ m) (hWords : Fits m operandBound) :
    ∀ ins ∈ Memory.ordinary program, Chronological.Fetch.FitsFields m (fields (some ins)) := by
  intro ins hMem
  obtain ⟨i, hIndex, rfl⟩ := List.mem_iff_getElem.mp hMem
  have bounds := operands_fit hWords i
  rw [List.getElem?_eq_getElem hIndex] at bounds
  have tag : Fits m (fields (some (Memory.ordinary program)[i])).opcode.val :=
    (fields (some (Memory.ordinary program)[i])).opcode.isLt.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hOp)
  exact ⟨tag, bounds⟩

/-- On the rounded border grid, a port plus one bit is at most the eighth
root of the ambient order. This also bounds the universal native time and
frame estimates for the fixed 115-register coefficient processor. -/
theorem exists_weighted_native_dimension_profile (programLength : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
      let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
      let low := n.log2 / 20
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
        let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
        let h := laneBits (2 * U) low
        let t := U - aux
        let k := RowAdjacency.busWidth 115 w 0 t
        let D := inputPortSize h low 115 k w
        ((D + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (8 : ℝ)⁻¹ ∧
          3878 + 351000 * D ≤ n ^ 2 ∧
          inputBase + 6 * D + 4 * programLength ≤ n ^ 2 ∧ 2 * w + 17 ≤ n := by
  obtain ⟨η₁, hη₁, H⟩ := exists_relay_cost_threshold
  obtain ⟨η₂, hη₂, HW⟩ := exists_word_cost_threshold
    (b := 1) (by norm_num) (cost := fun w => 2 * w + 17) (by fun_prop)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun ρ hρ hη => ?_⟩
  filter_upwards [H ρ hρ (hη.trans_le (min_le_left ..)),
    HW ρ hρ (hη.trans_le (min_le_right ..)),
    eventually_ge_atTop (max 355000 (1937 + 4 * programLength))] with n hb hw hn
  intro R w low b hb0 hb1 aux U h t k D
  have hc := hb b hb0 hb1 aux
  let port := Fintype.card (Clock.Port h low 115 k w)
  have hPort : port = D := clock_slot_count ..
  have hSmall : (((55 * D + 2 + 4 * D + 25) * (w + 1) : ℕ) : ℝ) ≤
      (n : ℝ) ^ (8 : ℝ)⁻¹ := by
    change (((55 * port + 2 + 4 * port + 25) * (w + 1) : ℕ) : ℝ) ≤ _ at hc
    simpa only [hPort] using hc
  have hn' : 1 ≤ n := by omega
  have hN : (n : ℝ) ^ (8 : ℝ)⁻¹ ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ n by exact_mod_cast hn') (by norm_num : (8 : ℝ)⁻¹ ≤ 1)
  have hD : ((D + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (8 : ℝ)⁻¹ := calc
    _ ≤ (((55 * D + 2 + 4 * D + 25) * (w + 1) : ℕ) : ℝ) := by
      exact_mod_cast (calc
        D + 1 ≤ 55 * D + 2 + 4 * D + 25 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
    _ ≤ _ := hSmall
  have hDn : D + 1 ≤ n := by exact_mod_cast hD.trans hN
  refine ⟨hD, ?_, ?_, ?_⟩
  · calc
      _ ≤ 355000 * n := by omega
      _ ≤ n * n := Nat.mul_le_mul_right _ (le_trans (le_max_left ..) hn)
      _ = _ := (sq n).symm
  · change 1937 + 6 * D + 4 * programLength ≤ n ^ 2
    have hTable := (le_max_right 355000 (1937 + 4 * programLength)).trans hn
    calc
      _ ≤ 7 * n := by omega
      _ ≤ n * n := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (sq n).symm
  · change ((2 * w + 17 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) at hw
    rw [Real.rpow_one] at hw
    exact_mod_cast hw

/-- The weighted native clock and packed-word count are at most quadratic on the
rounded border grid for the fixed 115-register coefficient processor. The proposed
width for its private arithmetic is at most linear in the ambient order. -/
theorem exists_weighted_native_profile (programLength : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
      let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
      let low := n.log2 / 20
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
        let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
        let h := laneBits (2 * U) low
        let t := U - aux
        let k := RowAdjacency.busWidth 115 w 0 t
        let D := inputPortSize h low 115 k w
        ∀ (v : Position h) (adviceLength : ℕ),
          3878 + serializedTicks v low t 115 k w adviceLength ≤ n ^ 2 ∧
          inputBase + 6 * D + 4 * programLength ≤ n ^ 2 ∧ 2 * w + 17 ≤ n := by
  obtain ⟨η, positive, bound⟩ := exists_weighted_native_dimension_profile programLength
  refine ⟨η, positive, fun ρ hρ hη => ?_⟩
  filter_upwards [bound ρ hρ hη] with n budget
  intro R w low b hb hb' aux U h t k D v adviceLength
  obtain ⟨_, ticks, cells, width⟩ := budget b hb hb' aux
  have clock : serializedTicks v low t 115 k w adviceLength ≤ 351000 * D := by
    have h := serializedTicks_le_portSize v low t 115 k w adviceLength
    change serializedTicks v low t 115 k w adviceLength ≤ 3000 * (117 * D) at h
    rw [← Nat.mul_assoc, show (3000 * 117 : ℕ) = 351000 by decide] at h
    exact h
  exact ⟨(Nat.add_le_add_left clock _).trans ticks, cells, width⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

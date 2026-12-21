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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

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
  simp only [requestEncoding, framedInput, length_encProd, encUnary_apply,
    List.length_replicate] at len ⊢
  omega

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
    (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 := by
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
    ∀ ins ∈ program.map RegisterTrace.Jobs.Instruction.native,
      Chronological.Fetch.FitsFields m (fields (some ins)) := by
  intro ins hMem
  obtain ⟨i, hIndex, rfl⟩ := List.mem_iff_getElem.mp hMem
  have bounds := operands_fit hWords i
  rw [List.getElem?_eq_getElem hIndex] at bounds
  have tag : Fits m (fields (some (program.map RegisterTrace.Jobs.Instruction.native)[i])).opcode :=
    (fields_opcode_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hOp)
  exact ⟨tag, bounds⟩

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

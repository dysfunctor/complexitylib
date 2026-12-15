/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketStartup
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPrivateMachine

/-!
# Fixed-clock simulation of the serialized weighted bucket

The binary machine reads the width, native clock allowance and framed private
descriptor. It expands the raw cuts itself and runs the one exact-basis
processor using the checked cubic simulation.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Turing.MultiTapeTM
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- Request data carries a unary word width, native clock allowance, and private descriptor. -/
noncomputable abbrev requestEncoding := encProd encUnary (encProd encNat framedInput)

/-- The fixed private machine expands each accepted frame and returns its native verdict at
the prescribed clock. Only the preparation charge, word width, and native space/time profile
enter the size estimate. -/
theorem exists_serialized_private_machine :
    ∃ (n₀ tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ n w T frame value, n₀ ≤ n → InputFits w (frameWords frame) →
        (∃ t ≤ T, Executes w serializedProcessor (.init (frameWords frame)) value t) →
        (frameWords frame).length ≤ n ^ 2 → T ≤ n ^ 2 → w + 1 ≤ n →
        4 * (requestEncoding (w, T, frame)).length + frameCost frame ≤ n ^ 18 →
        let last := tm.runFrom (tm.initCfg (requestEncoding (w, T, frame))) (n ^ 20)
        last.Halted ∧ last.output = encNat value := by
  exact Circuits.Frontier.SixPartyLayout.NativeRawLocalJob.exists_framed_privateClock
    serializedProcessor framedInput frameWords frameCost (fun read => frameWords_inO.comp read)

open Layers Clock Chronological.Fetch


/-- A bound on the actual encoded request length suffices for the preparation
part of the weighted verifier clock. -/
theorem programRawFrame_preparation_bound {h low r k w m n T : ℕ} (head : Fin 1936 → ℕ)
    (v : Position h) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
    (start : RowAdjacency.Row r k) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (p : List (Jobs.Instruction .exact r)) (bits : Arc h → Port h low r k w → Bool) :
    let frame := (programRawFrame (low := low) head v arcs covers start slice p,
      List.ofFn (arcTape arcs bits))
    16 ≤ n → (requestEncoding (m, T, frame)).length ≤ n ^ 16 →
    4 * (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 := by
  intro frame hn hLength
  let length := (requestEncoding (m, T, frame)).length
  have hFrame : (framedInput frame).length ≤ length := by
    simp only [length, length_encProd]
    omega
  have hCost : frameCost frame ≤ 120 * ((framedInput frame).length + 1) :=
    programRawFrame_cost_le head v arcs covers start slice p bits
  have hf : 4 * length + frameCost frame ≤ 124 * (length + 1) := by omega
  have hPow : 1 ≤ n ^ 16 := Nat.one_le_pow _ _ (by omega)
  have hSquare : 248 ≤ n ^ 2 := (by decide : 248 ≤ 16 ^ 2).trans (Nat.pow_le_pow_left hn _)
  change 4 * length + frameCost frame ≤ n ^ 18
  calc
    _ ≤ 124 * (length + 1) := hf
    _ ≤ 248 * n ^ 16 := by
      exact (Nat.mul_le_mul_left 124 (show length + 1 ≤ 2 * n ^ 16 by omega)).trans_eq
        (by ring)
    _ ≤ n ^ 2 * n ^ 16 := Nat.mul_le_mul_right _ hSquare
    _ = _ := by rw [← Nat.pow_add]

/-- One private multitape machine evaluates the actual cursor-zero coefficient at the
prescribed clock on the constructed cut and instruction frame. -/
theorem exists_weighted_private_machine :
    ∃ (n₀ tapes : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM tapes Bool Q),
      ∀ {h low t r k w m : ℕ} (n : ℕ) (v : Position h) (hv : v.1.val = 0)
        (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
        (p : List (Jobs.Instruction .exact r))
        (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
        (cover : advice.length + t ≤ 2 ^ (h + low))
        (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
        (start : RowAdjacency.Row r k) (arcs : List (Arc h)) (covers : ∀ i, packetArc v i ∈ arcs)
        (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
        (memoryScratch : Data 89) (bits : Arc h → Port h low r k w → Bool),
        let slice := Clock.bucketAdvice h low t advice v.2
        let fixedAt := inputFixed h low r k w
        let tape := inputClip h low r k w
        let L := instructionArea h low r k w slice.length p.length
        let dispatch := ProgramTape.backend L
        let head := (initialWith dispatch v low t r k inputBase fixedAt tape advice (fun _ => 0)
          offsetScratch columnScratch eventScratch memoryScratch).regs
        let frame := (programRawFrame (low := low) head v arcs covers start slice p,
          List.ofFn (arcTape arcs bits))
        let T := 3878 + serializedTicks v low t r k w advice.length
        n₀ ≤ n → Fits m (fixedAt + 2 * (h + low)) → Fits m ((frameWords frame).length + 1) →
        (∀ i, Fits m (head i)) → Fits m (2 ^ (h + low)) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
        Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
        (∀ ins ∈ p, FitsFields m (fields (some ins))) →
        (frameWords frame).length ≤ n ^ 2 → T ≤ n ^ 2 → m + 1 ≤ n →
        4 * (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 →
        let last := tm.runFrom (tm.initCfg (requestEncoding (m, T, frame))) (n ^ 20)
        last.Halted ∧ last.output = encNat
          ((Clock.physicalNetwork (Clock.literals h low t advice)
            (Clock.length_literals advice cover) cmp control alu p start
              BucketTerminal.haltOne).tensor v bits) := by
  obtain ⟨n₀, tapes, Q, finite, tm, machine⟩ := exists_serialized_private_machine
  refine ⟨n₀, tapes, Q, finite, tm, ?_⟩
  intro h low t r k w m n v hv cmp control alu p advice cover dense start arcs covers
    offsetScratch columnScratch eventScratch memoryScratch bits slice fixedAt tape L dispatch head
    frame T hThreshold hRoom hEnd hHead hTime hRows hK hW hArith hTwo hSmall hFields hCells hTicks
    hWidth hSetup last
  let words := inputWords head v arcs covers start slice bits ++ ProgramTape.words p
  have heq : frameWords frame = words := programRawFrame_words head v arcs covers start slice p bits
  have hEnd' : Fits m (words.length + 1) := heq ▸ hEnd
  have hFits : InputFits m words :=
    inputWords_program_fits head v arcs covers start slice bits p hEnd' hHead hFields
  obtain ⟨y, hRun, _, _, hValue⟩ := serializedInputCode_exec v hv cmp control alu p advice cover
    dense start arcs covers offsetScratch columnScratch eventScratch memoryScratch bits hRoom hEnd'
      hHead hTime hRows hK hW hArith hTwo hSmall hFields
  have execution :
      ∃ j ≤ T, Executes m serializedProcessor (.init words) (y.regs inputVerdict) j := by
    have hT : 3877 + serializedTicks v low t r k w advice.length + 1 = T := by
      dsimp only [T]
      omega
    rw [← hT]
    exact serializedProcessor_exec words y hRun
  obtain ⟨halt, out⟩ := machine n m T frame (y.regs inputVerdict) hThreshold
    (heq.symm ▸ hFits) (heq.symm ▸ execution) hCells hTicks hWidth hSetup
  exact ⟨halt, out.trans (congrArg encNat hValue)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

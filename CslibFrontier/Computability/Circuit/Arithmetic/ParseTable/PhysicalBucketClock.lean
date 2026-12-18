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
    serializedProcessor framedInput frameWords frameCost
    (frameWords_inO.mono_le (fun _ => Nat.le_add_left _ _) fun _ => le_rfl)

open Layers Clock Chronological.Fetch

/-- A quadratic factor covers the linear frame expansion and the copy of the request. -/
theorem request_preparation_bound {m T n : ℕ} (frame : RawFrame × List Bool)
    (hCost : frameCost frame ≤ 120 * ((framedInput frame).length + 1))
    (hn : 16 ≤ n) (hLength : (requestEncoding (m, T, frame)).length ≤ n ^ 16) :
    4 * (requestEncoding (m, T, frame)).length + frameCost frame ≤ n ^ 18 := by
  let length := (requestEncoding (m, T, frame)).length
  have hFrame : (framedInput frame).length ≤ length := by
    simp only [length, length_encProd]
    omega
  have hPow : 1 ≤ n ^ 16 := Nat.one_le_pow _ _ (by omega)
  have hSquare : 248 ≤ n ^ 2 := (by decide : 248 ≤ 16 ^ 2).trans (Nat.pow_le_pow_left hn _)
  calc
    _ ≤ 248 * n ^ 16 := by omega
    _ ≤ n ^ 2 * n ^ 16 := Nat.mul_le_mul_right _ hSquare
    _ = _ := by rw [← Nat.pow_add]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

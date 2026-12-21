/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketTerminal
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyWeightedBucket

/-!
# Interpret the native bucket output in the compressor field

All native row and memory tests are literal Boolean predicates. The natural
bucket output casts to the same selected tensor over a commutative semiring
when that semiring interprets the terminal return weight by the same cast.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers Jobs RowAdjacency PublicWiring

private theorem lastWeight_natCast {R : Type*} [CommSemiring R] {h low t r k w : ℕ}
    (pre : ℕ) (cap : pre + t = 2 ^ (h + low)) (start : Row r k) (g : Result r → ℕ)
    (l : Lane h) (z : Local pre cap.le (Tick r k w) l) :
    (lastWeight (R := ℕ) pre cap start g l z : R) =
      lastWeight pre cap start (fun x => (g x : R)) l z := by
  dsimp only [lastWeight]
  split
  · cases read : readRow (field pre cap.le Tick.row (fun _ => start) l z
        (Batcher.coordinates h low (finalPos h low)).2) with
    | none => simp only [Option.elim, Nat.cast_zero]
    | some _ => simp only [Option.elim]
  · exact Nat.cast_one

private theorem weightedBucket_natCast {R : Type*} [CommSemiring R] {h low t r k w : ℕ}
    (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → ℕ)
    (l : Lane h) (literal : Offset low → BitString (EventOutput.outputWidth w))
    (out inc : Port h low r k w → Bool) :
    (weightedBucket (R := ℕ) pre cap cmp control alu p start g l literal out inc : R) =
      weightedBucket pre cap cmp control alu p start (fun x => (g x : R)) l literal out inc := by
  rw [weightedBucket_eq_checks, weightedBucket_eq_checks]
  split
  · exact lastWeight_natCast _ _ _ _ _ _
  · exact Nat.cast_zero

/-- The actual issued bucket equals the natural verifier output cast to the
coefficient semiring. The two sides use the same public data and port words. -/
theorem physicalBucketTensor_natCast {R : Type*} [CommSemiring R] {h low t r k w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (bound : advice.length + t ≤ 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → ℕ)
    (v : Position h) (hv : v.1.val = 0) (bits : Arc h → Port h low r k w → Bool) :
    ((physicalNetwork (literals h low t advice) (length_literals advice bound)
      cmp control alu p start g).tensor v bits : R) =
      (physicalNetwork (literals h low t advice) (length_literals advice bound)
        cmp control alu p start (fun x => (g x : R))).tensor v bits := by
  rw [tensor_eq_issuedBucket advice bound cmp control alu p start g v hv bits,
    tensor_eq_issuedBucket advice bound cmp control alu p start (fun x => (g x : R)) v hv bits]
  split
  · exact weightedBucket_natCast _ _ _ _ _ _ _ _ _ _ _ _
  · exact Nat.cast_zero

/-- With the actual terminal test the native output is a single Boolean word. -/
theorem physicalBucketTensor_haltOne_le_one {h low t r k w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (bound : advice.length + t ≤ 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k)
    (v : Position h) (hv : v.1.val = 0) (bits : Arc h → Port h low r k w → Bool) :
    (physicalNetwork (literals h low t advice) (length_literals advice bound)
      cmp control alu p start BucketTerminal.haltOne).tensor v bits ≤ 1 := by
  rw [tensor_eq_issuedBucket advice bound cmp control alu p start BucketTerminal.haltOne v hv bits]
  split
  · rw [weightedBucket_eq_checks]
    split
    · dsimp only [lastWeight]
      split
      · let q := Batcher.coordinates h low (finalPos h low)
        cases hRow : readRow (field _ _ Tick.row (fun _ => start) v.2 _ q.2) with
        | none => exact Nat.zero_le _
        | some result =>
          cases result with
          | next _ => exact Nat.zero_le _
          | halt value => exact Nat.lt_succ_iff.mp (Bool.toNat_lt (decide (value = 1)))
          | fault => exact Nat.zero_le _
      · exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

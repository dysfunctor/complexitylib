/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.GenericRAM.Native.BooleanFold
import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import CslibFrontier.Computability.GenericRAM.Native.MeasurementFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives

/-!
# Streaming binary-index, Boolean-cube, and signed-measurement fold controls

Boundary, carry-order, noncommutativity, arithmetic, and negative-guard (`fail_if_success`) tests
for `IndexFold`, `BooleanFold`, and `MeasurementFold`.
-/

namespace CslibFrontierTests.StreamingIndexFold

section IndexFold

open Cslib.GenericRAM Turing.MultiTapeTM
open Cslib.GenericRAM.IndexFold

-- Empty (`n = 0`), single round (`n = 1`), ascending order, carry `7 → 8`, noncommutative order,
-- captured data, and pure bit-stream fold.
example :
    run (fun p : ℕ × ℕ => p.1 + p.2 + 100) 0 7 = (0, 7) ∧
    run (fun p : ℕ × List ℕ => p.2 ++ [p.1]) 5 [] = (5, [0, 1, 2, 3, 4]) ∧
    run (fun p : ℕ × ℕ => p.2 + p.1) 9 0 = (9, 36) ∧
    run (fun p : ℕ × ℕ => 10 * p.2 + p.1) 4 0 = (4, 123) ∧
    run (fun p : ℕ × ℕ => p.1) 1 99 = (1, 0) ∧
    run (fun p : ℕ × (ℕ × List ℕ) => (p.2.1, p.2.2 ++ [p.1 + p.2.1])) 3 (7, []) =
      (3, (7, [7, 8, 9])) ∧
    ([] : List Bool).foldl (fun n b => 2 * n + if b then 1 else 0) 7 = 7 ∧
    [true, false, true].foldl (fun n b => 2 * n + if b then 1 else 0) 0 = 5 := by
  decide

-- Missing callback certificate and final-state-only bound cannot discharge `IndexFold` obligations.
example {α β : Type} {input : α ↪ List Bool} {enc : β ↪ List Bool}
    {n : α → ℕ} {initial : α → β} {_body : ℕ × β → β}
    (_cn : NativeCertificate n input encNat)
    (_ci : NativeCertificate initial input enc) : True := by
  fail_if_success
    have : IsComputable (fun a => run _body (n a) (initial a)) input
        (encProd encNat enc) := by
      exact (certificate _cn _ci (by assumption)).isComputable
  trivial

example {β : Type} (enc : β ↪ List Bool) (body : ℕ × β → β) (initial : β)
    (n j B : ℕ) (_hj : j ≤ n) (_hfinal : (enc (run body n initial).2).length ≤ B) : True := by
  fail_if_success
    have : (encProd encNat enc (run body j initial)).length ≤
        2 * (encNat n).length + 1 + B := by
      exact length_run_le body initial _hj (by assumption)
  trivial

private noncomputable def keepCertificate :
    NativeCertificate (fun p : ℕ × Bool => p.2) (encProd encNat encBool) encBool :=
  NativeCertificate.linear (ComputableInOWithOutput.snd encNat encBool)

-- Binary carry has quadratic successor TIME (`32`) and linear charged WORKSPACE (`20`).
example :
    (roundCertificate keepCertificate).time (7, true) = 32 ∧
    (roundCertificate keepCertificate).space (7, true) = 20 := by
  decide

-- Noncommutative paired stream callback (`remember`) and zero-round emission (`repeatedWord`).
private def remember (s : Bool × Bool) (b : Bool) : Bool × Bool := (s.1, b)

example :
    ([] : List Bool).foldl remember (true, false) = (true, false) ∧
    [true, false].foldl remember (true, true) = (true, false) ∧
    [false, true].foldl remember (true, true) = (true, true) :=
  ⟨rfl, rfl, rfl⟩

end IndexFold

section BooleanFold

open Cslib.BitString Cslib.GenericRAM Turing.MultiTapeTM
open Cslib.GenericRAM.BooleanFold

-- `lowBits` boundaries, `n = 0` single empty assignment, LSB-first carry `01 → 10`, captured acc,
-- and `StreamAcc`/`VisitItem`/`CallbackInput` equality separation.
example :
    lowBits 0 12345 = [] ∧
    lowBits 4 0 = [false, false, false, false] ∧
    lowBits 3 8 = [false, false, false] ∧
    lowBits 3 9 = [true, false, false] ∧
    run (fun p : CallbackInput ℕ => p.acc + 1) 0 0 = (1, ⟨0, 1⟩) ∧
    run (fun p : CallbackInput (List (List Bool)) => p.acc ++ [p.word]) 2 [] =
      (4, ⟨2, [[false, false], [true, false], [false, true], [true, true]]⟩) ∧
    run (fun p : CallbackInput (ℕ × ℕ) =>
      (p.acc.1, p.acc.2 + p.width + if p.word.headD false then p.acc.1 else 0))
      2 (7, 0) = (4, ⟨2, (7, 22)⟩) ∧
    (⟨2, 0⟩ : StreamAcc ℕ) ≠ ⟨2, 1⟩ ∧
    (⟨2, 0⟩ : StreamAcc ℕ) ≠ ⟨3, 0⟩ ∧
    (⟨1, [false]⟩ : VisitItem) ≠ ⟨2, [false]⟩ ∧
    (⟨⟨1, [false]⟩, 0⟩ : CallbackInput ℕ) ≠ ⟨⟨1, [true]⟩, 0⟩ ∧
    (encNat (2 ^ 8)).length = 9 := by
  decide

example {β : Type} (enc : β ↪ List Bool) (_body : CallbackInput β → β)
    (initial : ℕ → β) (_ci : NativeCertificate (fun n : ℕ => n) encUnary encUnary)
    (_initial : NativeCertificate initial encUnary enc) : True := by
  fail_if_success
    have : IsComputable (fun n : ℕ => run _body n (initial n))
        encUnary (encStreamState enc) := by
      exact (certificate _ci _initial (by assumption)).isComputable
  trivial

/-- `encStreamAcc`, `encStreamState`, `encVisitItem`, and `encCallbackInput` preserve the exact
bit-strings of the former tuple encodings. -/
example {β : Type} (encB : β ↪ List Bool) (s : StreamAcc β) :
    encStreamAcc encB s = encProd encUnary encB (s.width, s.acc) := rfl

example {β : Type} (encB : β ↪ List Bool) (j : ℕ) (s : StreamAcc β) :
    encStreamState encB (j, s) = encProd encNat (encProd encUnary encB) (j, (s.width, s.acc)) := rfl

example (v : VisitItem) :
    encVisitItem v = encProd encUnary encBits (v.width, v.word) := rfl

example {β : Type} (encB : β ↪ List Bool) (inp : CallbackInput β) :
    encCallbackInput encB inp =
      encProd (encProd encUnary encBits) encB ((inp.width, inp.word), inp.acc) := rfl

end BooleanFold

section MeasurementFold

open Cslib.GenericRAM Cslib.Radix Turing.MultiTapeTM
open Cslib.GenericRAM.MeasurementFold

-- Signed `measurementValues`, `run` boundary/order, large zero-exponent `count`, binary sub/div
-- (including div-by-0), `Int.subNatNat`, and `Radix.digit 0`/`1`.
example :
    (measurementValues 0 100 123 = [] ∧
      measurementValues 3 0 999 = [0, 0, 0] ∧
      measurementValues 2 1 0 = [-1, -1] ∧
      measurementValues 2 1 4 = [0, 0] ∧
      measurementValues 2 1 8 = [1, 1] ∧
      measurementValues 2 1 9 = [-1, -1]) ∧
    (run (fun p : CallbackInput ℕ => p.acc + 1) ⟨0, 123⟩ 0 = (1, ⟨⟨0, 123⟩, 1⟩) ∧
      run (fun p : CallbackInput ℕ => p.acc + 1) ⟨4, 0⟩ 0 = (1, ⟨⟨4, 0⟩, 1⟩) ∧
      run (fun p : CallbackInput (List (List ℤ)) => p.acc ++ [p.values]) ⟨2, 1⟩ [] =
        (9, ⟨⟨2, 1⟩, [[-1, -1], [0, -1], [1, -1], [-1, 0], [0, 0], [1, 0],
          [-1, 1], [0, 1], [1, 1]]⟩) ∧
      run (fun p : CallbackInput (ℕ × List ℤ) =>
        (p.acc.1, p.acc.2 ++ [p.values.headD 0 + (p.acc.1 : ℤ) + p.radius])) ⟨1, 1⟩ (7, []) =
        (3, ⟨⟨1, 1⟩, (7, [7, 8, 9])⟩)) ∧
    (count ⟨8, 1⟩ = 6561 ∧ (encNat (count ⟨8, 1⟩)).length = 13) ∧
    (count ⟨0, 1000⟩ = 1 ∧ count ⟨1000, 0⟩ = 1) ∧
    (((BinarySub.digitPairs (3, 5)).foldl BinarySub.subStep (false, [])).1 = true ∧
      ((13 : ℕ).bits.reverse.foldl (BinaryDiv.divModStep 3) (0, 0)) = (4, 1) ∧
      ((13 : ℕ).bits.reverse.foldl (BinaryDiv.divModStep 0) (0, 0)) = (0, 13) ∧
      (Int.subNatNat 2 5 = -3 ∧ encIntBin (Int.subNatNat 2 5) = [true, true, true]) ∧
      (Int.subNatNat 5 2 = 3 ∧ Int.subNatNat 0 0 = 0) ∧
      (Cslib.Radix.digit 0 13 0 = 13 ∧ Cslib.Radix.digit 0 13 1 = 0) ∧
      Cslib.Radix.digit 1 999 5 = 0) ∧
    (measurementValues 3 0 0 = [0, 0, 0] ∧ measurementValues 2 2 17 = [0, 1] ∧
      (encList encIntBin (measurementValues 3 0 0)).length = 9 ∧
      (encList encIntBin (measurementValues 2 2 20)).length = 14) :=
  ⟨by decide, by decide, by decide, by simp [count], by decide, by decide⟩

-- A binary position certificate does not discharge `radix_digit`'s unary-position obligation.
example {α : Type} (enc : α ↪ List Bool) (_B _x _i : α → ℕ)
    (_hB : ComputableInPolyTime _B enc encNat) (_hx : ComputableInPolyTime _x enc encNat)
    (_hi : ComputableInPolyTime _i enc encNat) : True := by
  fail_if_success
    have : ComputableInPolyTime (fun a => Cslib.Radix.digit (_B a) (_x a) (_i a)) enc encNat := by
      exact ComputableInPolyTime.radix_digit.comp ((_hB.prod _hx).prod (by assumption))
  trivial

/-- `encParams`, `encStreamAcc`, `encStreamState`, `encVisitItem`, and `encCallbackInput` preserve
the exact bit-strings of the former tuple encodings. -/
example (p : Params) :
    encParams p = encProd encUnary encNat (p.dim, p.radius) := rfl

example {β : Type} (encB : β ↪ List Bool) (s : StreamAcc β) :
    encStreamAcc encB s = encProd (encProd encUnary encNat) encB ((s.dim, s.radius), s.acc) := rfl

example {β : Type} (encB : β ↪ List Bool) (j : ℕ) (s : StreamAcc β) :
    encStreamState encB (j, s) =
      encProd encNat (encProd (encProd encUnary encNat) encB) (j, ((s.dim, s.radius), s.acc)) :=
  rfl

example (v : VisitItem) :
    encVisitItem v = encProd (encProd encUnary encNat) (encList encIntBin)
      ((v.dim, v.radius), v.values) := rfl

example {β : Type} (encB : β ↪ List Bool) (inp : CallbackInput β) :
    encCallbackInput encB inp =
      encProd (encProd (encProd encUnary encNat) (encList encIntBin)) encB
        (((inp.dim, inp.radius), inp.values), inp.acc) := rfl

end MeasurementFold

end CslibFrontierTests.StreamingIndexFold

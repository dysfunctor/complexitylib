/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.UnaryMachines
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id

/-! # Boundary witnesses for `ComputableInO`, `ComputableInOWithOutput`, binary carries, and loops
-/

set_option linter.privateModule false

open Turing.MultiTapeTM

namespace CslibFrontierTests.Internal.OLoops

private def word : List Bool ↪ List Bool := Function.Embedding.refl _

private def unitWord : Unit ↪ List Bool :=
  ⟨fun _ => [], by intro a b _; cases a; cases b; rfl⟩

/-! ## Uncharged streaming identity vs charged `ComputableInOWithOutput` -/

-- Copying arbitrary words writes unbounded output with zero workspace.
private theorem streamingIdentity :
    ComputableInO (fun w : List Bool => w) word word List.length (fun _ => 0) := by
  refine ⟨1, ?_⟩
  obtain ⟨k, State, hfinite, tm, htm⟩ := computableInTimeAndSpace_id (enc := word)
  refine ⟨k, State, hfinite, tm, fun w => ?_⟩
  simpa only [one_mul, word, Function.Embedding.refl_apply, zero_add] using
    show tm.ComputesInTimeAndSpace w w (w.length + 1) 1 from
      ⟨(htm w).1, (htm w).2.1, (htm w).2.2.mono (Nat.zero_le 1)⟩

-- Charged `ComputableInOWithOutput` rejects zero workspace on unbounded outputs, and degree 0 is
-- refuted.
example :
    (¬ ComputableInOWithOutput (fun w : List Bool => w) word word List.length (fun _ => 0)) ∧
    ¬ DegreeBounded (List.length (α := Bool)) List.length 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, _, hl⟩
    have hc := hl (List.replicate (c + 1) true)
    simp only [word, Function.Embedding.refl_apply, List.length_replicate, zero_add, mul_one] at hc
    omega
  · rintro ⟨c, hc⟩
    have := hc (List.replicate (c + 1) true)
    simp only [pow_zero, mul_one, List.length_replicate] at this
    omega

/-! ## Binary carry-chain boundary -/

private theorem carryChain (k : ℕ) :
    NatSucc.incr true (List.replicate k true) =
      List.replicate k false ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [List.replicate_succ, NatSucc.incr, List.cons_append] using
      congrArg (List.cons false) ih

example :
    NatSucc.incr true [] = [true] ∧
    NatSucc.incr true [true] = [false, true] ∧
    NatSucc.incr true (List.replicate 128 true) = List.replicate 128 false ++ [true] ∧
    encNat 0 = [] ∧ encNat 1 = [true] :=
  ⟨rfl, rfl, carryChain 128, rfl, rfl⟩

/-! ## Binary counted iteration: growing output and zero-workspace boundaries -/

private theorem prefix_iterate (k : ℕ) :
    (fun w : List Bool => true :: w)^[k] [] = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, List.replicate_succ]

private theorem growingOutput :
    ComputableInOWithOutput (fun n : ℕ => List.replicate n true) encNat encBits
    (fun n => (encNat n).length + (encNat n).length +
      (n + 1) * (n + n + ((encNat n).length + 1) ^ 2))
    (fun n => (encNat n).length + 0 + n + n + (encNat n).length) := by
  have hn : ComputableInOWithOutput (fun n : ℕ => n) encNat encNat
      (fun n => (encNat n).length) (fun n => (encNat n).length) := .of_eq fun _ => rfl
  have hi : ComputableInOWithOutput (fun _ : ℕ => ([] : List Bool)) encNat encBits
      (fun n => (encNat n).length) (fun _ => 0) := .constZero []
  have hs : ComputableInOWithOutput (fun w : List Bool => true :: w) encBits encBits
      List.length List.length := .of_linear (.of_transducer
        Internal.Unary.unarySuccTransducer fun w => (Internal.Unary.unarySuccRun w).1.symm)
  have h := ComputableInOWithOutput.iterate hn hi hs (R := id) (Q := id) (B := id)
    (fun n j hj => by simpa only [prefix_iterate, List.length_replicate, id_eq] using hj)
    (fun n j hj => by simpa only [prefix_iterate, List.length_replicate, id_eq] using hj)
    (fun n j hj => by
      simpa only [prefix_iterate, encBits_apply, List.length_replicate, id_eq] using hj)
  simpa only [prefix_iterate, id_eq] using h

example (T : ℕ → ℕ) :
    Internal.BinaryCounter.countStep Nat.succ (some (0, 7)) = none ∧
    Internal.BinaryCounter.countStep Nat.succ (some (1, 7)) = some (0, 8) ∧
    Internal.BinaryCounter.countStep Nat.succ none = none ∧
    (Internal.BinaryCounter.countStep Nat.succ)^[5] (some (5, 3)) = some (0, 8) ∧
    ComputableInOWithOutput (fun _ : ℕ => ()) encNat unitWord
      (fun n => (encNat n).length + (encNat n).length +
        (n + 1) * (0 + 0 + ((encNat n).length + 1) ^ 2))
      (fun n => (encNat n).length + 0 + 0 + 0 + (encNat n).length) ∧
    ¬ ComputableInOWithOutput (fun n : ℕ => List.replicate n true) encNat encBits T (fun _ => 0) :=
      by
  refine ⟨rfl, rfl, rfl, by decide, ?_, ?_⟩
  · have hn₀ : ComputableInOWithOutput (fun n : ℕ => n) encNat encNat
        (fun n => (encNat n).length) (fun n => (encNat n).length) := .of_eq fun _ => rfl
    have hi₀ : ComputableInOWithOutput (fun _ : ℕ => ()) encNat unitWord
        (fun n => (encNat n).length) (fun _ => 0) := .constZero ()
    have hs₀ : ComputableInOWithOutput (fun u : Unit => u) unitWord unitWord
        (fun _ => 0) (fun _ => 0) := .of_eq fun _ => rfl
    have h := ComputableInOWithOutput.iterate hn₀ hi₀ hs₀ (R := fun _ => 0) (Q := fun _ => 0)
      (B := fun _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ _ _ => by change 0 ≤ 0; exact le_rfl)
    exact h.of_enc_eq (g := fun _ : ℕ => ()) fun _ => rfl
  · rintro ⟨c, _, hlen⟩
    have h := hlen (c + 1)
    simp only [encBits_apply, List.length_replicate, Nat.zero_add, Nat.mul_one] at h
    omega

/-! ## Runtime-word fold and captured-parameter fold witnesses -/

private theorem parity :
    ComputableInOWithOutput (fun w : List Bool => w.foldl Bool.xor false) encBits encBool
    (fun w => w.length + w.length + (w.length + 1) * (4 + 1 + w.length))
    (fun w => w.length + 0 + 4 + 1 + w.length) := by
  have hlist : ComputableInOWithOutput (fun w : List Bool => w) encBits encBits
      List.length List.length := .of_eq fun _ => rfl
  have hinit : ComputableInOWithOutput (fun _ : List Bool => false) encBits encBool
      List.length (fun _ => 0) := .constZero false
  have hstep : ComputableInOWithOutput (fun p : Bool × Bool => Bool.xor p.1 p.2)
      (encProd encBool encBool) encBool
      (fun p => (encProd encBool encBool p).length)
      (fun p => (encProd encBool encBool p).length) := .of_linear (.of_finite _)
  apply ComputableInOWithOutput.foldl hlist hinit hstep (R := fun _ => 4) (Q := fun _ => 4)
    (B := fun _ => 1)
  · intro w i _; simp
  · intro w i _; simp
  · intro w i _; simp

private def context : Bool × List Bool ↪ List Bool := encProd encBool encBits

private def capturedStep (flag state bit : Bool) : Bool := state && if flag then bit else !bit

private theorem captured :
    ComputableInOWithOutput (fun p : Bool × List Bool => p.2.foldl (capturedStep p.1) true)
      context encBool
      (fun p => (context p).length + (context p).length + (context p).length +
        (p.2.length + 1) * (10 + 1 + (encBool p.1).length + (encBits p.2).length))
      (fun p => (context p).length + (context p).length + 0 + 10 + 1 +
        (encBool p.1).length + (encBits p.2).length) := by
  have hpar : ComputableInOWithOutput Prod.fst context encBool
      (fun p => (context p).length) (fun p => (context p).length) := .fst _ _
  have hlist : ComputableInOWithOutput Prod.snd context encBits
      (fun p => (context p).length) (fun p => (context p).length) := .snd _ _
  have hinit : ComputableInOWithOutput (fun _ : Bool × List Bool => true) context encBool
      (fun p => (context p).length) (fun _ => 0) := .constZero true
  have hstep :
    ComputableInOWithOutput (fun p : (Bool × Bool) × Bool => capturedStep p.1.1 p.1.2 p.2)
      (encProd (encProd encBool encBool) encBool) encBool
      (fun p => (encProd (encProd encBool encBool) encBool p).length)
      (fun p => (encProd (encProd encBool encBool) encBool p).length) := .of_linear (.of_finite _)
  apply ComputableInOWithOutput.foldlWith hpar hlist hinit hstep
    (R := fun _ => 10) (Q := fun _ => 10) (B := fun _ => 1)
  · intro p i _; simp
  · intro p i _; simp
  · intro p i _; simp

example :
    [true, false].foldl (capturedStep true) true = false ∧
    [false, false].foldl (capturedStep false) true = true ∧
    ([] : List Bool).foldl Bool.xor false = false ∧
    [true, false, true].foldl Bool.xor false = false ∧
    ¬ (∀ word : List Bool, ∀ i ≤ word.length,
      (((word.take i).foldl (fun state _ => state ++ state) [true]).length ≤ 1)) := by
  refine ⟨rfl, rfl, rfl, rfl, fun h => ?_⟩
  have := h [false] 1 (by decide)
  simp at this

end CslibFrontierTests.Internal.OLoops

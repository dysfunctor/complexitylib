/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegisterHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# A native short-circuit branch for dependent history decoders

The first verdict controls entry to a child program. On acceptance the child may itself
reject, in which case its returned zero is carried back to the original verdict register.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeCheckedChoice

open WordRAM

variable {r s : ℕ}

def code (p : Code .exact r) (result : Fin r) (q : Code .exact s) (zero childResult : Fin s) :
    Code .exact (r + s) :=
  let flag := result.castAdd s
  .seq (p.rename (Fin.castAdd s)) (.branch (.lt (Fin.natAdd r zero) flag)
    (.seq (q.rename (Fin.natAdd r)) (.op (.copy flag (Fin.natAdd r childResult))))
    (.op (.copy flag flag)))

/-- A rejected prefix skips all child work and preserves the memory at the instant of
rejection. A successful prefix runs only its decoded child's continuation on that memory. -/
theorem exec {I J : Type} {w t u : ℕ} {p : Code .exact r} {q : Code .exact s}
    (result : Fin r) (zero childResult : Fin s) {x y : Data r} (regs : Fin s → ℕ)
    (first : ExecWithin w p x y t) (zeroAt : regs zero = 0)
    (choice : Option I) (tail : I → Option J) (verdict : y.regs result = choice.isSome.toNat)
    (P : I → Data s → Prop)
    (next : ∀ i, choice = some i → ∃ z, ExecWithin w q ⟨regs, y.mem⟩ z u ∧
      z.regs childResult = (tail i).isSome.toNat ∧ P i z) :
    ∃ z, ExecWithin w (code p result q zero childResult) (NativeOrdered.banks x regs) z
        (t + (if choice.isSome then u + 2 else 3)) ∧
      z.regs (result.castAdd s) = (choice.bind tail).isSome.toNat ∧
      (choice = none → z.mem = y.mem) ∧ ∀ i, choice = some i → P i (z.comap (Fin.natAdd r)) := by
  let mid := NativeOrdered.banks y regs
  have run := NativeOrdered.banks_exec first regs
  have flag : mid.regs (result.castAdd s) = choice.isSome.toNat :=
    (Fin.append_left ..).trans verdict
  have ref : mid.regs (Fin.natAdd r zero) = 0 := (Fin.append_right ..).trans zeroAt
  cases h : choice with
  | none =>
    have no : ¬(Cond.lt (Fin.natAdd r zero) (result.castAdd s)).Holds mid := by
      change ¬mid.regs _ < mid.regs _
      rw [ref, flag, h]
      exact Nat.lt_irrefl 0
    refine ⟨mid, run.seq (ExecWithin.branch_neg no ExecWithin.copy_self), ?_, fun _ => rfl,
      fun _ eq => by cases eq⟩
    simpa only [h, Option.bind_none, Option.isSome_none, Bool.toNat_false] using flag
  | some i =>
    obtain ⟨z, child, ans, payload⟩ := next i h
    have yes : (Cond.lt (Fin.natAdd r zero) (result.castAdd s)).Holds mid := by
      change mid.regs _ < mid.regs _
      rw [ref, flag, h]
      exact Nat.zero_lt_one
    have view : mid.comap (Fin.natAdd r) = ⟨regs, y.mem⟩ :=
      Data.ext (funext fun j => Fin.append_right _ _ j) rfl
    let hi : Fin s → Fin (r + s) := Fin.natAdd r
    let out := z.extend hi mid
    have called := (view.symm ▸ child).rename (Fin.natAdd_injective s r)
    have back : out.regs (hi childResult) = (tail i).isSome.toNat :=
      (Data.extend_regs_of_eq (Fin.natAdd_injective s r) z mid childResult _ rfl).trans ans
    let final := out.set (result.castAdd s) (out.regs (hi childResult))
    have cp : ExecWithin (B := .exact) w (.op (.copy (result.castAdd s) (hi childResult)))
        out final 1 := ExecWithin.copy
    have finalView : final.comap hi = z := by
      refine Data.ext (funext fun j => ?_) rfl
      have disj : hi j ≠ result.castAdd s := by
        intro eq
        have val := congrArg Fin.val eq
        change r + j.val = result.val at val
        omega
      change Function.update out.regs (result.castAdd s) _ (hi j) = z.regs j
      rw [Function.update_of_ne disj]
      exact Data.extend_regs_of_eq (Fin.natAdd_injective s r) z mid j _ rfl
    refine ⟨final, run.seq (ExecWithin.branch_pos yes (called.seq cp)), ?_, ?_, ?_⟩
    · simpa only [final, Data.set, Function.update_self, Option.bind_some] using back
    · intro eq; cases eq
    · intro j eq
      cases eq
      exact finalView.symm ▸ payload

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeCheckedChoice

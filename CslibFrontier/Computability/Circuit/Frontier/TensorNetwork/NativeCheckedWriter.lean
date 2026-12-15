/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedChoice
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Run the selected output writer after a native decoder

The writer needs a scratch register initialized to zero for the branch test. The original
verdict survives because every instruction of the writer uses the upper register bank.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeCheckedWriter

open WordRAM

@[expose] def code {r s : ℕ} (p : Code .exact r) (flag : Fin r) (q : Code .exact s) (zero : Fin s) :
    Code .exact (r + s) :=
  .seq (p.rename (Fin.castAdd s)) (.branch (.lt (Fin.natAdd r zero) (flag.castAdd s))
    (q.rename (Fin.natAdd r)) (.op (.copy (flag.castAdd s) (flag.castAdd s))))

/-- Dispatch on the live verdict and expose the accepted writer's full register and memory view. -/
theorem exec_view {I : Type} {r s w t u : ℕ} {p : Code .exact r} {q : Code .exact s}
    {x y : Data r}
    (flag : Fin r) (zero : Fin s) (regs : Fin s → ℕ) (run : ExecWithin w p x y t)
    (zeroAt : regs zero = 0) (choice : Option I) (verdict : y.regs flag = choice.isSome.toNat)
    (P : I → Data s → Prop) (write : ∀ i, choice = some i →
      ∃ z, ExecWithin w q ⟨regs, y.mem⟩ z u ∧ P i z) :
    ∃ z, ExecWithin w (code p flag q zero) (NativeOrdered.banks x regs) z
        (t + (if choice.isSome then u + 1 else 3)) ∧
      z.regs (flag.castAdd s) = choice.isSome.toNat ∧
      (choice = none → z.mem = y.mem) ∧
      ∀ i, choice = some i → P i (z.comap (Fin.natAdd r)) := by
  let mid := NativeOrdered.banks y regs
  have first := NativeOrdered.banks_exec run regs
  have bit : mid.regs (flag.castAdd s) = choice.isSome.toNat := (Fin.append_left ..).trans verdict
  have ref : mid.regs (Fin.natAdd r zero) = 0 := (Fin.append_right ..).trans zeroAt
  cases hit : choice with
  | none =>
    have skip : ¬(Cond.lt (Fin.natAdd r zero) (flag.castAdd s)).Holds mid := by
      change ¬mid.regs _ < mid.regs _
      rw [ref, bit, hit]
      exact Nat.lt_irrefl 0
    exact ⟨mid, first.seq (ExecWithin.branch_neg skip ExecWithin.copy_self), hit ▸ bit,
      fun _ => rfl, fun _ h => by cases h⟩
  | some i =>
    have take : (Cond.lt (Fin.natAdd r zero) (flag.castAdd s)).Holds mid := by
      change mid.regs _ < mid.regs _
      rw [ref, bit, hit]
      exact Nat.zero_lt_one
    obtain ⟨v, written, output⟩ := write i hit
    let high : Fin s → Fin (r + s) := Fin.natAdd r
    have start : mid.comap high = ⟨regs, y.mem⟩ :=
      Data.ext (funext fun j => Fin.append_right _ _ j) rfl
    have called := (start.symm ▸ written).rename (Fin.natAdd_injective s r)
    refine ⟨v.extend high mid, first.seq (ExecWithin.branch_pos take called), ?_,
      (fun h => by cases h), (fun j h => ?_)⟩
    · apply (Data.extend_regs_of_forall_ne v mid _ (fun j => ?_)).trans (hit ▸ bit)
      intro h
      have eq := congrArg Fin.val h
      change r + j.val = flag.val at eq
      omega
    · cases h
      rw [Data.comap_extend (Fin.natAdd_injective s r)]
      exact output

/-- A rejected branch retains the initialized upper register file together with the prefix
state. This applies to every execution at any sufficient clock. -/
theorem rejected_eq {r s w t u : ℕ} {p : Code .exact r} {q : Code .exact s}
    {x middle : Data r} {y : Data (r + s)} (flag : Fin r) (zero : Fin s)
    (regs : Fin s → ℕ) (run : ExecWithin w p x middle t)
    (zeroAt : regs zero = 0) (reject : middle.regs flag = 0)
    (guarded : ExecWithin w (code p flag q zero) (NativeOrdered.banks x regs) y u) :
    y = NativeOrdered.banks middle regs := by
  let mid := NativeOrdered.banks middle regs
  have skip : ¬(Cond.lt (Fin.natAdd r zero) (flag.castAdd s)).Holds mid := by
    change ¬mid.regs _ < mid.regs _
    rw [show mid.regs (Fin.natAdd r zero) = 0 from (Fin.append_right ..).trans zeroAt,
      show mid.regs (flag.castAdd s) = 0 from (Fin.append_left ..).trans reject]
    exact Nat.lt_irrefl 0
  have branch : ExecWithin w (code p flag q zero) (NativeOrdered.banks x regs) mid (t + 3) :=
    (NativeOrdered.banks_exec run regs).seq (ExecWithin.branch_neg skip ExecWithin.copy_self)
  obtain ⟨_, _, actual⟩ := guarded
  obtain ⟨_, _, skipped⟩ := branch
  exact (actual.unique skipped).1

/-- Keep the decoder's verdict and the accepted writer's memory result. -/
theorem exec {I : Type} {r s w t u : ℕ} {p : Code .exact r} {q : Code .exact s} {x y : Data r}
    (flag : Fin r) (zero : Fin s) (regs : Fin s → ℕ) (run : ExecWithin w p x y t)
    (zeroAt : regs zero = 0) (choice : Option I) (verdict : y.regs flag = choice.isSome.toNat)
    (P : I → (ℕ → ℕ) → Prop) (write : ∀ i, choice = some i →
      ∃ z, ExecWithin w q ⟨regs, y.mem⟩ z u ∧ P i z.mem) :
    ∃ z, ExecWithin w (code p flag q zero) (NativeOrdered.banks x regs) z
        (t + (if choice.isSome then u + 1 else 3)) ∧
      z.regs (flag.castAdd s) = choice.isSome.toNat ∧
      (choice = none → z.mem = y.mem) ∧ ∀ i, choice = some i → P i z.mem :=
  exec_view flag zero regs run zeroAt choice verdict (fun i z => P i z.mem) write

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeCheckedWriter

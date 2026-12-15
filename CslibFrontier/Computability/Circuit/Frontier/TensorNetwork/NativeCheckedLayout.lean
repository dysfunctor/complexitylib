/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegisterHandoff
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots

/-!
# Dispatch a child numbering pass only after successful admission

The verdict is checked before the layout register is inspected. A rejected shrinking tape
therefore requires no layout or numbered child. Both branches retain the original verdict.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeCheckedLayout

open WordRAM

variable {r s : ℕ}

def code (p : Code .exact r) (result layout : Fin r) (q : Code .exact s) (zero : Fin s) :
    Code .exact (r + (s + s)) :=
  let flag := result.castAdd (s + s)
  .seq (p.rename (Fin.castAdd (s + s))) (.branch (.lt (Fin.natAdd r (zero.castAdd s)) flag)
    (NativeSelectedSlots.dispatch (.op (.copy result result)) layout q zero)
    (.op (.copy flag flag)))

theorem exec {I : Type} {w t u : ℕ} {p : Code .exact r} {q : Code .exact s}
    (result layout : Fin r) (zero : Fin s) (regs : Bool → Fin s → ℕ)
    (isZero : regs false zero = 0) {x y : Data r} (run : ExecWithin w p x y t)
    (choice : Option I) (selected : I → Bool) (verdict : y.regs result = choice.isSome.toNat)
    (P : I → (ℕ → ℕ) → Prop) (child : ∀ i, choice = some i →
      y.regs layout = (selected i).toNat ∧ ∃ next, ExecWithin w q ⟨regs (selected i), y.mem⟩
        next u ∧ P i next.mem) :
    ∃ z, ExecWithin w (code p result layout q zero)
        (NativeOrdered.banks x (Fin.append (regs false) (regs true))) z
        (t + (if choice.isSome then u + 4 else 3)) ∧
      (∀ j, z.regs (j.castAdd (s + s)) = y.regs j) ∧ (choice = none → z.mem = y.mem) ∧
      ∀ i, choice = some i → P i z.mem := by
  let mid := NativeOrdered.banks y (Fin.append (regs false) (regs true))
  have first := NativeOrdered.banks_exec run (Fin.append (regs false) (regs true))
  have kept (j : Fin r) : mid.regs (j.castAdd (s + s)) = y.regs j := Fin.append_left ..
  have low : mid.regs (Fin.natAdd r (zero.castAdd s)) = 0 :=
    (Fin.append_right ..).trans ((Fin.append_left ..).trans isZero)
  cases h : choice with
  | none =>
    have stop : ¬(Cond.lt (Fin.natAdd r (zero.castAdd s)) (result.castAdd (s + s))).Holds mid := by
      change ¬mid.regs _ < mid.regs _
      rw [low, kept, verdict, h]
      exact Nat.lt_irrefl 0
    exact ⟨mid, first.seq (ExecWithin.branch_neg stop ExecWithin.copy_self), kept, fun _ => rfl,
      fun _ eq => by cases eq⟩
  | some i =>
    have go : (Cond.lt (Fin.natAdd r (zero.castAdd s)) (result.castAdd (s + s))).Holds mid := by
      change mid.regs _ < mid.regs _
      rw [low, kept, verdict, h]
      exact Nat.zero_lt_one
    obtain ⟨flag, body⟩ := child i h
    have idle : ExecWithin (B := .exact) w (.op (.copy result result)) y y 1 := ExecWithin.copy_self
    obtain ⟨z, later, ok, same⟩ := NativeSelectedSlots.dispatch_exec layout zero regs isZero idle
      (selected i) flag (P i) body
    have clocks : 1 + (u + 2) + 1 ≤ u + 4 := by omega
    refine ⟨z, first.seq ((later.branch_pos go).mono clocks), same, ?_, ?_⟩
    · intro eq; cases eq
    · intro j eq; cases eq; exact ok

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeCheckedLayout

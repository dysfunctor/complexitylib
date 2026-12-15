/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Stop the fixed-register block driver on the first rejected row

The flag in the loaded bank is the verdict of the last executed block. A zero sets the
row pointer to its limit immediately. The empty schedule begins with a verdict of one.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.DecisionLoop

open WordRAM ForbiddenRows Loop

variable {r w : ℕ}

def visit (link last : Code .exact r) (flag : Fin r) : Code .exact (r + 3) :=
  .seq (Loop.visit link last) (.branch (.lt (bank flag) one)
    (.op (.copy ptr stop)) (.op (.copy ptr ptr)))

def code (link last : Code .exact r) (flag : Fin r) : Code .exact (r + 3) :=
  .loop (.lt ptr stop) (visit link last flag)

def initial (base count : ℕ) (mem : ℕ → ℕ) : Data (r + 3) :=
  ⟨Fin.append (fun _ : Fin r => 1) ![base, base + r * count, 1], mem⟩

/-- Successful visits continue on the produced graph. The rejecting constructor needs only
the run of the first rejected row, however many public rows remain. -/
inductive Chain (w : ℕ) (link last : Code .exact r) (flag : Fin r) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Bool → Prop where
  | nil (base : ℕ) (mem : ℕ → ℕ) : Chain w link last flag base 0 0 0 mem mem true
  | reject {base more cost : ℕ} {mem : ℕ → ℕ} {y : Data r}
      (head : ExecWithin w (if more = 0 then last else link)
        ⟨fun j => mem (base + j.val), mem⟩ y cost) (no : y.regs flag = 0) :
      Chain w link last flag base (more + 1) cost 1 mem y.mem false
  | accept {base more cost tail used : ℕ} {mem final : ℕ → ℕ} {y : Data r} {answer : Bool}
      (head : ExecWithin w (if more = 0 then last else link)
        ⟨fun j => mem (base + j.val), mem⟩ y cost) (yes : y.regs flag = 1)
      (rest : Chain w link last flag (base + r) more tail used y.mem final answer) :
      Chain w link last flag base (more + 1) (cost + tail) (used + 1) mem final answer

/-- The driver clock charges only rows that were physically read. It preserves the exact
final memory and the verdict at the first rejection or at the end of the input. -/
theorem exec (link last : Code .exact r) (flag : Fin r) {base count cost used : ℕ}
    {mem final : ℕ → ℕ} {answer : Bool}
    (chain : Chain w link last flag base count cost used mem final answer)
    (fit : Fits w (base + r * count)) :
    ∃ z, ExecWithin w (code link last flag) (initial base count mem) z
        (cost + (2 * r + 8) * used + 2) ∧ z.mem = final ∧ z.regs (bank flag) = answer.toNat := by
  have hr : 0 < r := Nat.zero_lt_of_lt flag.isLt
  suffices loop : ∀ (x : Data (r + 3)), x.mem = mem → x.regs ptr = base →
      x.regs stop = base + r * count → x.regs one = 1 → x.regs (bank flag) = 1 →
      ∃ z, ExecWithin w (code link last flag) x z (cost + (2 * r + 8) * used + 2) ∧
        z.mem = final ∧ z.regs (bank flag) = answer.toNat by
    apply loop _ rfl <;> simp [initial, ptr, stop, one, bank, Fin.append_right, Fin.append_left]
  induction chain with
  | nil =>
    intro x hm hp hs _ ok
    refine ⟨x, ExecWithin.loop_exit ?_, hm, ok⟩
    change ¬x.regs ptr < x.regs stop
    simp [hp, hs]
  | @reject base more cost mem y head no =>
    intro x hm hp hs ho _
    have go : (Cond.lt ptr stop).Holds x := by
      change x.regs ptr < x.regs stop
      rw [hp, hs]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (Nat.zero_lt_succ _))
    obtain ⟨z, block, zm, _, _, zo, bankAt⟩ :=
      Loop.visit_exec link last x base more cost hr hp hs ho fit (hm.symm ▸ head)
    have bit := (bankAt flag).trans no
    have rejected : (Cond.lt (bank flag) one).Holds z := by
      change z.regs (bank flag) < z.regs one
      rw [bit, zo]
      decide
    let halted := z.set ptr (z.regs stop)
    have jump : ExecWithin (B := .exact) w (.op (.copy ptr stop)) z halted 1 := ExecWithin.copy
    have done : ¬(Cond.lt ptr stop).Holds halted := by
      change ¬Function.update z.regs ptr _ ptr < Function.update z.regs ptr _ stop
      rw [Function.update_self, Function.update_of_ne (show (stop : Fin (r + 3)) ≠ ptr by
        exact fun h => (by decide : (1 : Fin 3) ≠ 0) (Fin.natAdd_injective _ _ h))]
      exact Nat.lt_irrefl _
    refine ⟨halted, (ExecWithin.loop_iter go (block.seq (ExecWithin.branch_pos rejected jump))
      (ExecWithin.loop_exit done)).mono (by simp; omega), zm, ?_⟩
    change Function.update z.regs ptr _ (bank flag) = 0
    rw [Function.update_of_ne (show bank flag ≠ ptr by
      intro eq
      have val := congrArg Fin.val eq
      change flag.val = r + 0 at val
      omega)]
    exact bit
  | @accept base more cost tail used mem final y answer head yes rest ih =>
    intro x hm hp hs ho _
    have range : base + r * (more + 1) = base + r + r * more := by ring
    have go : (Cond.lt ptr stop).Holds x := by
      change x.regs ptr < x.regs stop
      rw [hp, hs]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (Nat.zero_lt_succ _))
    obtain ⟨z, block, zm, zp, zs, zo, bankAt⟩ :=
      Loop.visit_exec link last x base more cost hr hp hs ho fit (hm.symm ▸ head)
    have bit := (bankAt flag).trans yes
    have admitted : ¬(Cond.lt (bank flag) one).Holds z := by
      change ¬z.regs (bank flag) < z.regs one
      rw [bit, zo]
      decide
    obtain ⟨u, later, image, verdict⟩ := ih (range ▸ fit) z zm zp (zs.trans (hs.trans range)) zo bit
    refine ⟨u, (ExecWithin.loop_iter go (block.seq (ExecWithin.branch_neg admitted
      (ExecWithin.copy_self (d := ptr)))) later).mono ?_, image, verdict⟩
    rw [Nat.mul_succ]
    omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.DecisionLoop

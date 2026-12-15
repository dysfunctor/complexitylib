/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegionAdmission
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Compile the fixed refresh shape table into a native lookup

The direction at each old tie selects a branch. The leaves contain the public table bounds.
Only one branch for each coordinate is executed, regardless of the number of leaves.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeShapeLookup

open WordRAM

private abbrev ptr : Fin 6 := 0
private abbrev header : Fin 6 := 1
private abbrev one : Fin 6 := 2
private abbrev digit : Fin 6 := 3
private abbrev test : Fin 6 := 4
abbrev result : Fin 6 := 5

private def choose : (b : ℕ) → (Fin b → Code .exact 6) → Code .exact 6
  | 0, _ => .op (.const result 0)
  | b + 1, next => .seq (.op (.const test b)) (.branch (.eq digit test)
      (next (Fin.last b)) (choose b (next ∘ Fin.castSucc)))

private theorem choose_exec {b : ℕ} (next : Fin b → Code .exact 6) (i : Fin b)
    (x : Data 6) (selected : x.regs digit = i.val) {w T : ℕ} (fit : Fits w b)
    (Q : Data 6 → Prop)
    (run : ∀ y : Data 6, y.mem = x.mem → (∀ j ≠ test, y.regs j = x.regs j) →
      ∃ z, ExecWithin w (next i) y z T ∧ Q z) :
    ∃ z, ExecWithin w (choose b next) x z (3 * b + T) ∧ Q z := by
  induction b generalizing x with
  | zero => exact i.elim0
  | succ b ih =>
    let y := x.set test b
    have put : ExecWithin (B := .exact) w (.op (.const test b)) x y 1 :=
      ExecWithin.const (fit.of_le (Nat.le_succ _))
    have held (j) (h : j ≠ test) : y.regs j = x.regs j := Function.update_of_ne h ..
    have atTest : y.regs test = b := rfl
    refine Fin.lastCases (motive := fun i => x.regs digit = i.val →
      (∀ y : Data 6, y.mem = x.mem → (∀ j ≠ test, y.regs j = x.regs j) →
        ∃ z, ExecWithin w (next i) y z T ∧ Q z) →
      ∃ z, ExecWithin w (choose (b + 1) next) x z (3 * (b + 1) + T) ∧ Q z) ?_ ?_ i selected run
    · intro hit go
      obtain ⟨z, exec, out⟩ := go y rfl held
      have eq : (Cond.eq digit test).Holds y :=
        (held digit (by decide)).trans (hit.trans atTest.symm)
      exact ⟨z, (put.seq (ExecWithin.branch_pos eq exec)).mono (by omega), out⟩
    · intro j hit go
      have hj : y.regs digit = j.val := (held digit (by decide)).trans hit
      have miss : ¬(Cond.eq digit test).Holds y := by
        change y.regs digit ≠ y.regs test
        rw [hj, atTest]
        exact Nat.ne_of_lt j.isLt
      obtain ⟨z, sub, out⟩ := ih (next ∘ Fin.castSucc) j y hj (fit.of_le (Nat.le_succ _))
        (fun v mem regs => go v mem (fun k hk => (regs k hk).trans (held k hk)))
      exact ⟨z, (put.seq (ExecWithin.branch_neg miss sub)).mono (by omega), out⟩

private def advance : Code .exact 6 := ram_exact[
  digit ← *ptr; digit ← digit / header; digit ← digit + one; ptr ← ptr + one]

/-- Compile a table over bounded direction vectors, reading old widths in physical order. -/
def code (b : ℕ) : (k : ℕ) → ((Fin k → Fin b) → ℕ) → Code .exact 6
  | 0, table => .op (.const result (table Fin.elim0))
  | k + 1, table => .seq advance
      (choose b fun j => code b k (fun tail => table (Fin.cons j tail)))

/-- No copy of the direction vector or shape table is needed in the input memory. -/
theorem exec {k b w base head : ℕ} (table : (Fin k → Fin b) → ℕ) (dir : Fin k → Fin b)
    (x : Data 6) (addr : x.regs 0 = base) (cap : x.regs 1 = head) (unitAt : x.regs 2 = 1)
    (pos : 0 < head) (span : Fits w (base + k)) (digits : Fits w b)
    (values : ∀ z, Fits w (table z))
    (read : ∀ i, (dir i).val = x.mem (base + i.val) / head + 1) :
    ∃ y, ExecWithin w (code b k table) x y ((4 + 3 * b) * k + 1) ∧
      y.mem = x.mem ∧ y.regs result = table dir := by
  induction k generalizing base x with
  | zero =>
    have empty : Fin.elim0 = dir := funext fun i => i.elim0
    exact ⟨_, ExecWithin.const (values _), rfl, congrArg table empty⟩
  | succ k ih =>
    let d := dir 0
    have room := span.of_le (show base + 1 ≤ base + (k + 1) by omega)
    have read₀ : x.mem base / head + 1 = d.val := by simpa [d] using (read 0).symm
    have plus : Fits w (x.mem base / head + 1) := read₀ ▸ digits.of_le d.isLt.le
    have quotient := plus.of_le (Nat.le_add_right ..)
    obtain ⟨a, step, mem, p, h, oneAt, dAt⟩ : ∃ a, ExecWithin w advance x a 4 ∧
        a.mem = x.mem ∧ a.regs ptr = base + 1 ∧ a.regs header = head ∧
        a.regs one = 1 ∧ a.regs digit = d.val := by
      apply WP.exists_execWithin
      wram_exec [advance, addr, cap, unitAt, pos.ne', plus, quotient, room, read₀]
      exact ⟨rfl, rfl, cap, unitAt, rfl⟩
    let next (j : Fin b) := code b k fun tail => table (Fin.cons j tail)
    have tail (v : Data 6) (same : v.mem = a.mem) (keep : ∀ j ≠ test, v.regs j = a.regs j) :
        ∃ z, ExecWithin w (next d) v z ((4 + 3 * b) * k + 1) ∧
          z.mem = x.mem ∧ z.regs result = table dir := by
      obtain ⟨z, body, saved, out⟩ := ih (fun t => table (Fin.cons d t)) (dir ∘ Fin.succ) v
        ((keep ptr (by decide)).trans p) ((keep header (by decide)).trans h)
        ((keep one (by decide)).trans oneAt)
        (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using span)
        (fun t => values (Fin.cons d t)) (fun i => by
          rw [same, mem, show base + 1 + i.val = base + i.succ.val by
            change base + 1 + i.val = base + (i.val + 1); omega]
          exact read i.succ)
      have rebuild : Fin.cons d (dir ∘ Fin.succ) = dir := Fin.cons_self_tail dir
      exact ⟨z, body, saved.trans (same.trans mem), out.trans (congrArg table rebuild)⟩
    obtain ⟨z, run, out⟩ := choose_exec next d a dAt digits _ tail
    exact ⟨z, (step.seq run).mono (by rw [Nat.mul_succ]; omega), out⟩

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeShapeLookup

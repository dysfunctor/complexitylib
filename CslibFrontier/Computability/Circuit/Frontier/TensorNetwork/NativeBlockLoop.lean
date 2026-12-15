/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterLoad
public import CslibFrontier.Computability.WordRAM.RegisterFrame
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry

/-!
# Fixed-register loop for successive shrinking blocks

The loop loads one public argument row per block. Its cursor selects the program with
the graph handoff for interior rows and the terminal program for the last row.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Loop

open WordRAM ForbiddenRows

variable {r w : ℕ}

abbrev bank : Fin r → Fin (r + 3) := Fin.castAdd 3
abbrev ptr : Fin (r + 3) := Fin.natAdd r 0
abbrev stop : Fin (r + 3) := Fin.natAdd r 1
abbrev one : Fin (r + 3) := Fin.natAdd r 2

def visit (link last : Code .exact r) : Code .exact (r + 3) :=
  .seq (RegisterLoad.code ptr one bank)
    (.branch (.lt ptr stop) (link.rename bank) (last.rename bank))

/-- The instruction tree and register count are independent of the number of rows. -/
def code (link last : Code .exact r) : Code .exact (r + 3) :=
  .loop (.lt ptr stop) (visit link last)

/-- The row endpoints are the only variable initial register words. -/
def initial (base count : ℕ) (mem : ℕ → ℕ) : Data (r + 3) :=
  ⟨Fin.append (fun _ : Fin r => 0) ![base, base + r * count, 1], mem⟩

/-- Execution of successive blocks on the same memory. Each block starts with the register
words physically present at the cursor. The last block skips the next graph initialization. -/
inductive Chain (w : ℕ) (link last : Code .exact r) :
    ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | nil (base : ℕ) (mem : ℕ → ℕ) : Chain w link last base 0 0 mem mem
  | cons {base more cost tail : ℕ} {mem final : ℕ → ℕ} {y : Data r}
      (head : ExecWithin w (if more = 0 then last else link)
        ⟨fun i => mem (base + i.val), mem⟩ y cost)
      (rest : Chain w link last (base + r) more tail y.mem final) :
      Chain w link last base (more + 1) (cost + tail) mem final

/-- Consecutive segments can be joined whenever every row uses the same body. -/
theorem Chain.append {body : Code .exact r} {base n m time tail : ℕ}
    {mem middle final : ℕ → ℕ} (left : Chain w body body base n time mem middle)
    (right : Chain w body body (base + r * n) m tail middle final) :
    Chain w body body base (n + m) (time + tail) mem final := by
  induction left with
  | nil => simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using right
  | @cons base n cost prefixTime mem middle y head rest ih =>
    have address : base + r * (n + 1) = base + r + r * n := by
      rw [Nat.mul_succ]
      omega
    rw [address] at right
    have later := ih right
    have first : ExecWithin w (if n + m = 0 then body else body)
        ⟨fun i => mem (base + i.val), mem⟩ y cost := by
      simpa only [ite_self] using head
    have total : n + m + 1 = n + 1 + m := by omega
    have full : Chain w body body base (n + m + 1) (cost + (prefixTime + tail)) mem final :=
      .cons (y := y) first later
    simpa only [total, ← Nat.add_assoc] using full

private theorem disjoint (i : Fin r) (j : Fin 3) : bank i ≠ Fin.natAdd r j := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val = r + j.val at h
  have := i.isLt
  omega

theorem visit_exec (link last : Code .exact r) (x : Data (r + 3)) (base more cost : ℕ)
    {y : Data r} (hr : 0 < r) (hp : x.regs ptr = base)
    (hs : x.regs stop = base + r * (more + 1)) (ho : x.regs one = 1)
    (fit : Fits w (base + r * (more + 1)))
    (head : ExecWithin w (if more = 0 then last else link)
      ⟨fun i => x.mem (base + i.val), x.mem⟩ y cost) :
    ∃ z, ExecWithin w (visit link last) x z (2 * r + 1 + (cost + 2)) ∧ z.mem = y.mem ∧
      z.regs ptr = base + r ∧ z.regs stop = x.regs stop ∧ z.regs one = 1 ∧
      ∀ i, z.regs (Fin.castAdd 3 i) = y.regs i := by
  have endEq : base + r * (more + 1) = base + r + r * more := by ring
  have ne (a b : Fin 3) (h : a ≠ b) : Fin.natAdd r a ≠ Fin.natAdd r b :=
    fun eq => h (Fin.natAdd_injective _ _ eq)
  have inj := Fin.castAdd_injective r 3
  obtain ⟨u, load, mem, advance, loaded, keep⟩ := RegisterLoad.exec ptr one bank x inj
    (fun i => disjoint i 0) (fun i => disjoint i 2) (ne 0 2 (by decide)) ho
    (fit.of_le (by rw [hp, endEq]; omega))
  have view : u.comap bank = ⟨fun i => x.mem (base + i.val), x.mem⟩ :=
    Data.ext (funext fun i => (loaded i).trans (by rw [hp])) mem
  have step := (view.symm ▸ head).rename inj
  let z := y.extend bank u
  have save (j : Fin 3) : z.regs (Fin.natAdd r j) = u.regs (Fin.natAdd r j) :=
    Data.extend_regs_of_forall_ne y u _ (fun i => disjoint i j)
  have stopEq : u.regs stop = x.regs stop :=
    keep stop (ne 1 0 (by decide)) (fun i => disjoint i 1)
  have oneEq : u.regs one = x.regs one :=
    keep one (ne 2 0 (by decide)) (fun i => disjoint i 2)
  rw [hp] at advance
  refine ⟨z, load.seq ?_, rfl, (save 0).trans advance, (save 1).trans stopEq,
    (save 2).trans (oneEq.trans ho), fun i =>
      Data.extend_regs_of_eq inj y u i _ rfl⟩
  by_cases h : more = 0
  · simp only [h, ↓reduceIte] at step
    apply ExecWithin.branch_neg _ step
    change ¬u.regs ptr < u.regs stop
    simp [advance, stopEq, hs, h]
  · simp only [h, ↓reduceIte] at step
    apply (ExecWithin.branch_pos _ step).mono (by omega)
    change u.regs ptr < u.regs stop
    rw [advance, stopEq, hs, endEq]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (Nat.pos_of_ne_zero h))

/-- Execute the entire shared-memory chain using a single fixed program and three control
registers. The cost includes every row load, branch, loop test and final exit. -/
theorem exec (link last : Code .exact r) {base count cost : ℕ} {mem final : ℕ → ℕ}
    (hr : 0 < r) (chain : Chain w link last base count cost mem final)
    (fit : Fits w (base + r * count)) :
    ∃ z, ExecWithin w (code link last) (initial base count mem) z
      (cost + (2 * r + 5) * count + 2) ∧ z.mem = final := by
  suffices loop : ∀ (x : Data (r + 3)), x.mem = mem → x.regs ptr = base →
      x.regs stop = base + r * count → x.regs one = 1 →
      ∃ z, ExecWithin w (code link last) x z (cost + (2 * r + 5) * count + 2) ∧
        z.mem = final by
    apply loop _ rfl <;> simp [initial, ptr, stop, one, Fin.append_right]
  induction chain with
  | nil base mem =>
    intro x hm hp hs _
    refine ⟨x, ExecWithin.loop_exit ?_, hm⟩
    change ¬x.regs ptr < x.regs stop
    simp [hp, hs]
  | @cons base more cost tail mem final y head rest ih =>
    intro x hm hp hs ho
    have hrange : base + r * (more + 1) = base + r + r * more := by ring
    have go : (Cond.lt ptr stop).Holds x := by
      change x.regs ptr < x.regs stop
      rw [hp, hs]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (Nat.zero_lt_succ _))
    obtain ⟨z, run, zm, zp, zs, zo, _⟩ :=
      visit_exec link last x base more cost hr hp hs ho fit (hm.symm ▸ head)
    obtain ⟨u, later, um⟩ := ih (hrange ▸ fit) z zm zp (zs.trans (hs.trans hrange)) zo
    refine ⟨u, (ExecWithin.loop_iter go run later).mono ?_, um⟩
    rw [Nat.mul_succ]
    omega

/-- Execute all numbered rows, carrying an invariant from one physical job to the next. -/
theorem exec_numbered (body : Code .exact r) {base count : ℕ} {mem : ℕ → ℕ}
    (positive : 0 < r) (time : Fin count → ℕ) (ready : ℕ → (ℕ → ℕ) → Prop)
    (first : ready 0 mem)
    (step : ∀ (i : Fin count) (current : ℕ → ℕ), ready i.val current →
      ∃ next, Chain w body body (base + r * i.val) 1 (time i) current next ∧
        ready (i.val + 1) next)
    (fit : Fits w (base + r * count)) :
    ∃ z, ExecWithin w (code body body) (initial base count mem) z
      ((∑ i, time i) + (2 * r + 5) * count + 2) ∧ ready count z.mem := by
  let budget (k : ℕ) (bound : k ≤ count) := ∑ i : Fin k, time (Fin.castLE bound i)
  have prefixRun (k : ℕ) (bound : k ≤ count) :
      ∃ middle, Chain w body body base k (budget k bound) mem middle ∧ ready k middle := by
    induction k with
    | zero =>
      exact ⟨mem, by simpa only [budget, Fin.sum_univ_zero] using Chain.nil base mem, first⟩
    | succ k ih =>
      have smaller : k ≤ count := (Nat.le_succ _).trans bound
      obtain ⟨middle, prior, initial⟩ := ih smaller
      let i : Fin count := ⟨k, bound⟩
      obtain ⟨next, oneRow, later⟩ := step i middle initial
      have total : budget (k + 1) bound = budget k smaller + time i :=
        Fin.sum_univ_castSucc (fun j : Fin (k + 1) => time (Fin.castLE bound j))
      exact ⟨next, total.symm ▸ prior.append oneRow, later⟩
  obtain ⟨finish, calls, output⟩ := prefixRun count le_rfl
  simp only [budget, Fin.castLE_rfl, id_eq] at calls
  obtain ⟨z, run, memory⟩ := exec body body positive calls fit
  exact ⟨z, run, memory.symm ▸ output⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Loop

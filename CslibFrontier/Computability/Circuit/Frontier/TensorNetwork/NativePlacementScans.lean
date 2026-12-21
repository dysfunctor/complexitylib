/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RecordScan

/-!
# Sequential record output and single-word scatter

Specialize the permuted record scan to the row formats of the placement tables.
-/

public section

namespace Cslib.WordRAM.ExecWithin

/-- A counted loop writing one fixed-width record per iteration realizes the entire table.
The caller supplies the register invariant and the single-record execution. Reads outside the
output interval always see the original memory. -/
theorem loop_writeWords {r w ticks count width : ℕ} (visit : Code .exact r)
    (index limit : Fin r) (x : Data r) (base : ℕ) (mem : ℕ → ℕ)
    (row : Fin count → Fin width → ℕ)
    (state : Data r → Prop) (initial : state x) (zero : x.regs index = 0) (input : x.mem = mem)
    (stop : ∀ z, state z → z.regs limit = count)
    (step : ∀ z, state z → (∀ a, a < base ∨ base + width * count ≤ a → z.mem a = mem a) →
      ∀ h : z.regs index < count, ∃ y, ExecWithin w visit z y ticks ∧ state y ∧
        y.regs index = z.regs index + 1 ∧
        y.mem = writeWords z.mem (base + width * z.regs index) (row ⟨z.regs index, h⟩)) :
    ∃ y, ExecWithin w (.loop (.lt index limit) visit) x y ((ticks + 2) * count + 2) ∧
      (∀ i c, y.mem (base + width * i.val + c.val) = row i c) ∧
      ∀ a, a < base ∨ base + width * count ≤ a → y.mem a = mem a := by
  subst mem
  obtain ⟨y, run, _, saved, frame⟩ := loop_permuteRows (ticks := ticks) visit
    (.lt index limit) x base (Equiv.refl _) row
    (fun j z => state z ∧ z.regs index = j) ⟨initial, zero⟩ (by
      intro j z hz
      change z.regs index < z.regs limit ↔ j < count
      rw [stop z hz.1, hz.2]) (by
      rintro ⟨j, hj⟩ z ⟨fixed, atIndex⟩ frame
      change z.regs index = j at atIndex
      subst j
      obtain ⟨y, run, fixed', inc, written⟩ := step z fixed frame hj
      exact ⟨y, run, ⟨fixed', inc⟩, written⟩)
  exact ⟨y, run, saved, frame⟩

end Cslib.WordRAM.ExecWithin

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open WordRAM

/-- A count-controlled native loop writes one distinct word per input ordinal.
The destination permutation can differ from the order of the input scan. -/
theorem scatterWords {R w len base ticks : ℕ} (cursor count : Fin R) (body : Code .exact R)
    (dest : Fin len ≃ Fin len) (word : Fin len → ℕ) (layout : Data R → Prop) (x : Data R)
    (start : x.regs cursor = 0) (cfg : layout x) (lim : ∀ v, layout v → v.regs count = len)
    (emit : ∀ v (u : Fin len), v.regs cursor = u.val → layout v →
      (∀ z < base, v.mem z = x.mem z) →
      ∃ y, ExecWithin w body v y ticks ∧ y.regs cursor = u.val + 1 ∧ layout y ∧
        y.mem = Function.update v.mem (base + (dest u).val) (word u)) :
    ∃ y, ExecWithin w (.loop (.lt cursor count) body) x y ((ticks + 2) * len + 2) ∧
      y.regs cursor = len ∧ (∀ u, y.mem (base + (dest u).val) = word u) ∧
      ∀ z, z < base ∨ base + len ≤ z → y.mem z = x.mem z := by
  obtain ⟨y, run, ⟨_, done⟩, cells, frame⟩ := ExecWithin.loop_permuteRows (ticks := ticks)
    body (.lt cursor count) x base dest (fun i (_ : Fin 1) => word i)
    (fun j v => layout v ∧ v.regs cursor = j) ⟨cfg, start⟩ (by
      intro j v hv
      change v.regs cursor < v.regs count ↔ j < len
      rw [lim v hv.1, hv.2]) (by
      intro i v hv frame
      obtain ⟨y, run, inc, next, saved⟩ := emit v i hv.2 hv.1 (fun z hz => frame z (.inl hz))
      refine ⟨y, run, ⟨next, inc⟩, ?_⟩
      rw [Nat.one_mul]
      exact saved)
  rw [Nat.one_mul] at frame
  refine ⟨y, run, done, fun i => ?_, frame⟩
  simpa only [Nat.one_mul, Fin.val_zero, Nat.add_zero] using cells i 0


end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

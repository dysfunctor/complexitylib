/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.GhostLoop

/-!
# Scanning fixed-width records and scattering individual words

A counted loop writes one record per iteration, tracking progress by row number
or by a memory address. For key rows each record pairs a key with its original
ordinal. The scan preserves memory outside the output records, including input
tables before them. A one-word scan also permits permuted destinations for rank and cache tables.
-/

public section

namespace Cslib.WordRAM.ExecWithin

/-- A row scan and a one-word scatter differ only in the record width and the permutation of
the destinations. Track completed records in scan order and use injectivity to protect them. -/
private theorem loop_permuteRows {r w ticks count width : ℕ} (visit : Code .exact r)
    (guard : Cond r) (x : Data r) (base : ℕ) (mem : ℕ → ℕ)
    (dest : Equiv.Perm (Fin count)) (row : Fin count → Fin width → ℕ)
    (state : ℕ → Data r → Prop) (initial : state 0 x) (input : x.mem = mem)
    (test : ∀ j z, state j z → (guard.Holds z ↔ j < count))
    (step : ∀ (j : Fin count) z, state j.val z →
      (∀ a, a < base ∨ base + width * count ≤ a → z.mem a = mem a) →
      ∃ y, ExecWithin w visit z y ticks ∧ state (j.val + 1) y ∧
        y.mem = writeWords z.mem (base + width * (dest j).val) (row j)) :
    ∃ y, ExecWithin w (.loop guard visit) x y ((ticks + 2) * count + 2) ∧
      state count y ∧ (∀ i c, y.mem (base + width * (dest i).val + c.val) = row i c) ∧
      ∀ a, a < base ∨ base + width * count ≤ a → y.mem a = mem a := by
  let offset (i : Fin count) := base + width * (dest i).val
  let I (j : ℕ) (z : Data r) := state j z ∧ j ≤ count ∧
    (∀ (i : Fin count) (c : Fin width), i.val < j → z.mem (offset i + c.val) = row i c) ∧
    ∀ a, a < base ∨ base + width * count ≤ a → z.mem a = mem a
  have start : I 0 x :=
    ⟨initial, Nat.zero_le _, fun _ _ h => (Nat.not_lt_zero _ h).elim, fun a _ => congrFun input a⟩
  have sep {u v : ℕ} (h : u < v) : base + width * u + width ≤ base + width * v := by
    rw [Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left width h) base
  have advance (j : ℕ) (z : Data r) (hz : I j z) (more : guard.Holds z) :
      ∃ k y, ExecWithin w visit z y ticks ∧ I k y ∧ count - k < count - j := by
    obtain ⟨fixed, _, prior, frame⟩ := hz
    have go := (test j z fixed).mp more
    let current : Fin count := ⟨j, go⟩
    obtain ⟨y, run, fixed', written⟩ := step current z fixed frame
    have keep (a : ℕ) (ha : a < offset current ∨ offset current + width ≤ a) :
        y.mem a = z.mem a := by
      rw [written, writeWords_of_not_owns]
      exact fun h => ha.elim (Nat.not_lt_of_ge h.1) (Nat.not_le_of_lt h.2)
    refine ⟨j + 1, y, run, ⟨fixed', go, ?_, ?_⟩, by omega⟩
    · intro i c hi
      by_cases now : i = current
      · subst i
        rw [written]
        exact writeWords_add_fin ..
      have earlier : i.val < j := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi)
        (fun he => now (Fin.ext he))
      refine (keep _ ?_).trans (prior i c earlier)
      rcases lt_or_gt_of_ne (dest.injective.ne now) with h | h
      · exact .inl ((Nat.add_lt_add_left c.isLt (offset i)).trans_le (sep h))
      · exact .inr ((sep h).trans (Nat.le_add_right ..))
    · intro a ha
      refine (keep a ?_).trans (frame a ha)
      exact ha.imp (fun h => h.trans_le (Nat.le_add_right ..))
        (fun h => (sep (dest current).isLt).trans h)
  obtain ⟨j, y, run, ⟨fixed, le, saved, frame⟩, halt⟩ :=
    loop_invariant_state I (fun k => count - k) advance start
  have last := le.antisymm (Nat.le_of_not_lt (mt (test j y fixed).mpr halt))
  subst j
  refine ⟨y, ?_, fixed, fun i c => saved i c i.isLt, frame⟩
  simpa only [Nat.sub_zero, Nat.mul_comm count] using run

/-- Realize fixed-width records with a semantic row number. The loop may track progress
with a physical address instead of an explicit record counter. -/
theorem loop_writeWords_state {r w ticks count width : ℕ} (visit : Code .exact r)
    (guard : Cond r) (x : Data r) (base : ℕ) (mem : ℕ → ℕ) (row : Fin count → Fin width → ℕ)
    (state : ℕ → Data r → Prop) (initial : state 0 x) (input : x.mem = mem)
    (test : ∀ j z, state j z → (guard.Holds z ↔ j < count))
    (step : ∀ (j : Fin count) z, state j.val z →
      (∀ a, a < base ∨ base + width * count ≤ a → z.mem a = mem a) →
      ∃ y, ExecWithin w visit z y ticks ∧ state (j.val + 1) y ∧
        y.mem = writeWords z.mem (base + width * j.val) (row j)) :
    ∃ y, ExecWithin w (.loop guard visit) x y ((ticks + 2) * count + 2) ∧
      state count y ∧ (∀ i c, y.mem (base + width * i.val + c.val) = row i c) ∧
      ∀ a, a < base ∨ base + width * count ≤ a → y.mem a = mem a :=
  loop_permuteRows visit guard x base mem (Equiv.refl _) row state initial input test step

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
  obtain ⟨y, run, _, saved, frame⟩ := loop_writeWords_state (ticks := ticks) visit
    (.lt index limit) x base mem row
    (fun j z => state z ∧ z.regs index = j) ⟨initial, zero⟩ input (by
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
    body (.lt cursor count) x base x.mem dest (fun i (_ : Fin 1) => word i)
    (fun j v => layout v ∧ v.regs cursor = j) ⟨cfg, start⟩ rfl (by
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

/-- A linear scan writes two consecutive words per row and preserves the surrounding memory. -/
theorem scanPairs {R w src base ticks : ℕ} (cursor count : Fin R) (emit : Code .exact R)
    (left right : Fin src → ℕ) (C : Data R → Prop) (a : Data R) (start : a.regs cursor = 0)
    (config : C a) (count_eq : ∀ v, C v → v.regs count = src)
    (write : ∀ (v : Data R) (u : Fin src), v.regs cursor = u.val → C v →
      (∀ z < base, v.mem z = a.mem z) →
      ∃ y, ExecWithin w emit v y ticks ∧ y.regs cursor = u.val + 1 ∧ C y ∧
        y.mem = Function.update (Function.update v.mem (base + 2 * u.val) (left u))
          (base + 2 * u.val + 1) (right u)) :
    ∃ y, ExecWithin w (.loop (.lt cursor count) emit) a y ((ticks + 2) * src + 2) ∧
      y.regs cursor = src ∧
      (∀ i : Fin src, y.mem (base + 2 * i.val) = left i ∧
        y.mem (base + 2 * i.val + 1) = right i) ∧
      ∀ z, z < base ∨ base + 2 * src ≤ z → y.mem z = a.mem z := by
  obtain ⟨y, run, ⟨_, done⟩, cells, frame⟩ := ExecWithin.loop_writeWords_state
    (ticks := ticks) emit (.lt cursor count) a base a.mem (fun i => ![left i, right i])
    (fun j v => C v ∧ v.regs cursor = j) ⟨config, start⟩ rfl (by
      intro j v hv
      change v.regs cursor < v.regs count ↔ j < src
      rw [count_eq v hv.1, hv.2]) (by
      intro i v hv frame
      obtain ⟨y, run, inc, cfg, mem⟩ := write v i hv.2 hv.1 (fun z hz => frame z (.inl hz))
      exact ⟨y, run, ⟨cfg, inc⟩, mem⟩)
  exact ⟨y, run, done, fun i => ⟨cells i 0, cells i 1⟩, frame⟩

/-- A linear scan materializes the two-word key/source records for the sort. -/
theorem scanKeyRows {R w src dst base ticks : ℕ} (cursor count : Fin R) (emit : Code .exact R)
    (owner : Fin src → Fin dst) (C : Data R → Prop) (a : Data R) (start : a.regs cursor = 0)
    (config : C a) (count_eq : ∀ v, C v → v.regs count = src)
    (write : ∀ (v : Data R) (u : Fin src), v.regs cursor = u.val → C v →
      (∀ z < base, v.mem z = a.mem z) →
      ∃ y, ExecWithin w emit v y ticks ∧ y.regs cursor = u.val + 1 ∧ C y ∧
        y.mem = Function.update (Function.update v.mem (base + 2 * u.val) (owner u).val)
          (base + 2 * u.val + 1) u.val) :
    ∃ y, ExecWithin w (.loop (.lt cursor count) emit) a y ((ticks + 2) * src + 2) ∧
      y.regs cursor = src ∧ Realization.HoldsRecords 2 base (rows owner) y.mem ∧
      ∀ z, z < base ∨ base + 2 * src ≤ z → y.mem z = a.mem z := by
  obtain ⟨y, run, eq, stored, frame⟩ := scanPairs (base := base) cursor count emit
    (fun i => (owner i).val) Fin.val C a start config count_eq write
  exact ⟨y, run, eq, (holdsRecords_rows_iff owner).mpr stored, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

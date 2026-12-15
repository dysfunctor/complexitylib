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
      ∀ a, a < base ∨ base + width * count ≤ a → y.mem a = mem a := by
  let I (j : ℕ) (z : Data r) := state j z ∧ j ≤ count ∧
    (∀ (i : Fin count) (c : Fin width), i.val < j →
      z.mem (base + width * i.val + c.val) = row i c) ∧
    ∀ a, a < base ∨ base + width * count ≤ a → z.mem a = mem a
  have start : I 0 x :=
    ⟨initial, Nat.zero_le _, fun _ _ h => (Nat.not_lt_zero _ h).elim, fun a _ => congrFun input a⟩
  have advance (j : ℕ) (z : Data r) (hz : I j z) (more : guard.Holds z) :
      ∃ k y, ExecWithin w visit z y ticks ∧ I k y ∧ count - k < count - j := by
    obtain ⟨fixed, _, prior, frame⟩ := hz
    have go := (test j z fixed).mp more
    obtain ⟨y, run, fixed', written⟩ := step ⟨j, go⟩ z fixed frame
    have keep (a : ℕ) (ha : a < base + width * j ∨
        base + width * j + width ≤ a) : y.mem a = z.mem a := by
      rw [written, writeWords_of_not_owns]
      change ¬(base + width * j ≤ a ∧ a < base + width * j + width)
      omega
    refine ⟨j + 1, y, run, ⟨fixed', go, ?_, ?_⟩, by omega⟩
    · intro i c hi
      by_cases now : i = ⟨j, go⟩
      · subst i
        rw [written]
        exact writeWords_add_fin ..
      have ne : i.val ≠ j := fun h => now (Fin.ext h)
      have earlier : i.val < j := by omega
      have bound := Nat.mul_le_mul_left width earlier
      rw [Nat.mul_succ] at bound
      exact (keep _ (.inl (by omega))).trans (prior i c earlier)
    · intro a ha
      have bound := Nat.mul_le_mul_left width go
      rw [Nat.mul_succ] at bound
      exact (keep a (by omega)).trans (frame a ha)
  obtain ⟨j, y, run, ⟨fixed, le, saved, frame⟩, halt⟩ :=
    loop_invariant_state I (fun k => count - k) advance start
  have done := mt (test j y fixed).mpr halt
  have last : j = count := by omega
  subst j
  refine ⟨y, ?_, fixed, fun i c => saved i c i.isLt, frame⟩
  simpa only [Nat.sub_zero, Nat.mul_comm count] using run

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
  let inv (v : Data R) := layout v ∧ v.regs cursor ≤ len ∧
    (∀ u : Fin len, u.val < v.regs cursor → v.mem (base + (dest u).val) = word u) ∧
    ∀ z, z < base ∨ base + len ≤ z → v.mem z = x.mem z
  have first : inv x := ⟨cfg, by omega, fun _ h => by omega, fun _ _ => rfl⟩
  have advance (v : Data R) (valid : inv v) (more : (Cond.lt cursor count).Holds v) :
      ∃ y, ExecWithin w body v y ticks ∧ inv y ∧ len - y.regs cursor < len - v.regs cursor := by
    obtain ⟨state, _, written, frame⟩ := valid
    change v.regs cursor < v.regs count at more
    rw [lim v state] at more
    let i : Fin len := ⟨v.regs cursor, more⟩
    obtain ⟨y, run, idx, next, mem⟩ := emit v i rfl state (fun z hz => frame z (.inl hz))
    change y.regs cursor = v.regs cursor + 1 at idx
    refine ⟨y, run, ⟨next, by omega, ?_, ?_⟩, by omega⟩
    · intro u hu
      rw [mem]
      by_cases eq : u = i
      · subst u; simp
      · have diff : base + (dest u).val ≠ base + (dest i).val :=
          fun h => eq (dest.injective (Fin.ext (Nat.add_left_cancel h)))
        rw [Function.update_of_ne diff]
        apply written
        have ne : u.val ≠ v.regs cursor := fun h => eq (Fin.ext h)
        omega
    · intro z hz
      have bound := (dest i).isLt
      simpa only [mem, Function.update_of_ne (show z ≠ base + (dest i).val by omega)] using
        frame z hz
  obtain ⟨y, run, ⟨last, bound, written, frame⟩, done⟩ :=
    ExecWithin.loop_invariant (cond := .lt cursor count) inv (fun v => len - v.regs cursor)
      advance first
  change ¬ y.regs cursor < y.regs count at done
  rw [lim y last] at done
  have eq : y.regs cursor = len := by omega
  exact ⟨y, by simpa only [start, Nat.sub_zero, Nat.mul_comm len] using run, eq,
    fun u => written u (eq ▸ u.isLt), frame⟩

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
  refine ⟨y, run, eq, ?_, frame⟩
  intro i hi col
  have h : i < src := by simpa [rows] using hi
  have pair := stored ⟨i, h⟩
  have hf : i < (List.finRange src).length := by simpa using h
  have lookup : (rows owner)[i] = row owner ⟨i, h⟩ :=
    (List.getElem_map (row owner) (l := List.finRange src) (h := hi)).trans
      (congrArg (row owner) (List.getElem_finRange hf))
  rw [lookup]
  fin_cases col
  · exact pair.1
  · exact pair.2

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

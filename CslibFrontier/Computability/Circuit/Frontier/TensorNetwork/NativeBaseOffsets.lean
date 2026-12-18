/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeForbiddenRow
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Computing all tag offsets of a selected shrinking summand

A single base-order loop fills the scratch row, selects the least free tag and
stores it at the current vertex. Both the offset array and scratch may start
with arbitrary contents. The time per vertex depends only on the level degree.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeOffsets

open BitString (zmodEquivFin)
open WordRAM

private abbrev inputs : Fin 16 → Fin 23 := Fin.castAdd 7
private abbrev search : Fin 7 → Fin 23 := Fin.natAdd 16
private abbrev cursor : Fin 23 := inputs 0
private abbrev offsetReg : Fin 23 := inputs 5
private abbrev addr : Fin 23 := inputs 10
private abbrev scratch : Fin 23 := inputs 13
private abbrev count : Fin 23 := inputs 14
private abbrev one : Fin 23 := inputs 15
private abbrev searchBase : Fin 23 := search 0
private abbrev value : Fin 23 := search NativeFreeLabel.result

private theorem inputs_inj : Function.Injective inputs := Fin.castAdd_injective _ _
private theorem search_inj : Function.Injective search := Fin.natAdd_injective _ _

private def save : Code .exact 23 :=
  ram_exact[addr ← offsetReg + cursor; *addr ← value; cursor ← cursor + one]

private def visit (j : ℕ) : Code .exact 23 :=
  let d := 2 ^ j
  let len := length d
  .seq ((NativeRow.fill j len).rename inputs) (.seq (.op (.copy searchBase scratch))
    (.seq ((NativeFreeLabel.code (2 ^ tagBits d) len).rename search) save))

/-- The fixed-degree offset program runs until the base cursor reaches the supplied count. -/
def code (j : ℕ) : Code .exact 23 := .loop (.lt cursor count) (visit j)

/-- Registers for a loop starting at vertex zero. -/
def initial (T : Arrays) (n j base : ℕ) (mem : ℕ → ℕ) : Data 23 :=
  ⟨![0, 2 ^ j, T.targets, T.inverse, T.shifts, T.offsets, 2 * 2 ^ j + 1 + j,
    2 ^ tagBits (2 ^ j), 0, 0, 0, 0, 0, base, n, 1, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- Instruction allowance per loop body, including storage of the new offset. -/
def visitTime (j : ℕ) : ℕ :=
  let d := 2 ^ j
  33 * length d + (6 * length d + 4) * 2 ^ tagBits d + 8

private def Config (T : Arrays) (n j base : ℕ) (x : Data 23) : Prop :=
  ∀ i : Fin 16, 0 < i.val → (i.val < 8 ∨ 13 ≤ i.val) →
    x.regs (inputs i) = (initial T n j base x.mem).regs (inputs i)

variable {n j r out w base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) {T : Arrays}

private theorem visit_exec (space : NativeEntry.Space T n j r w)
    (parent : NativeRow.Before T n j base)
    (room : Fits w (base + length (2 ^ j))) (x : Data 23) (cfg : Config T n j base x)
    (v : Fin n) (idx : x.regs cursor = v.val) (graph : Graph A T x.mem)
    (earlier : ∀ u : Fin n, u < v → x.mem (T.offsets + u.val) =
      (zmodEquivFin _ (step.geometry.offset u)).val) :
    ∃ y, ExecWithin w (visit j) x y (visitTime j) ∧ Config T n j base y ∧
      y.regs cursor = v.val + 1 ∧
      y.mem (T.offsets + v.val) = (zmodEquivFin _ (step.geometry.offset v)).val ∧
      ∀ z, z ≠ T.offsets + v.val → (z < base ∨ base + length (2 ^ j) ≤ z) →
        y.mem z = x.mem z := by
  let len := length (2 ^ j)
  have arg (i : Fin 16) (pos : 0 < i.val := by decide)
      (bounded : i.val < 8 ∨ 13 ≤ i.val := by decide) := cfg i pos bounded
  have ready : NativeEntry.Ready T j v.val (x.comap inputs) :=
    ⟨idx, arg 1, arg 2, arg 3, arg 4, arg 5, arg 6, arg 7⟩
  obtain ⟨a, rows, ⟨stored, outside⟩, _⟩ := ExecWithin.rename_post inputs_inj
    (NativeRow.fill_exec space parent v (x.comap inputs) ready (arg 13) room graph
      (fun u hu => (earlier u hu) ▸ (zmodEquivFin _ (step.geometry.offset u)).isLt) len le_rfl)
  have kept (i : Fin 16) (h : i.val < 8 ∨ 13 ≤ i.val) : a.regs (inputs i) = x.regs (inputs i) :=
    rows.regs_eq (Code.preserves_rename inputs_inj (NativeRow.preserves j len i h))
  let b := a.set searchBase (a.regs scratch)
  have prep : ExecWithin (B := .exact) w (.op (.copy searchBase scratch)) a b 1 := ExecWithin.copy
  have address : (b.comap search).regs 0 = base := (kept 13 (.inr le_rfl)).trans (arg 13)
  have select := step.nativeOffsetVisit_exec v (b.comap search) address room space.tags
  obtain ⟨c, rc, ⟨cmem, result⟩, external⟩ := ExecWithin.rename_post search_inj (select (by
    intro t
    apply (ForbiddenRows.mem_iff step graph v earlier t).trans
    constructor
    · rintro ⟨h, eq⟩
      exact ⟨h.val, h.isLt, (stored h h.isLt).trans eq⟩
    · rintro ⟨i, hi, eq⟩
      exact ⟨⟨i, hi⟩, (stored ⟨i, hi⟩ hi).symm.trans eq⟩))
  have cm : c.mem = a.mem := cmem
  have restored (i : Fin 16) (h : i.val < 8 ∨ 13 ≤ i.val) :
      c.regs (inputs i) = x.regs (inputs i) := by
    have off (q : Fin 7) : search q ≠ inputs i := fun he => by
      have eq := congrArg Fin.val he
      change 16 + q.val = i.val at eq
      have lt := i.isLt
      omega
    have fresh : inputs i ≠ searchBase := (off 0).symm
    exact (external _ off).trans ((show b.regs (inputs i) = a.regs (inputs i) by
      wram_simp [b, fresh]).trans (kept i h))
  have cv : c.regs cursor = v.val := (restored 0 (.inl (by decide))).trans idx
  have off : c.regs offsetReg = T.offsets := (restored 5 (.inl (by decide))).trans (arg 5)
  have inc : c.regs one = 1 := (restored 15 (.inr (by decide))).trans (arg 15)
  have word : c.regs value = (zmodEquivFin _ (step.geometry.offset v)).val := result
  let dest := T.offsets + v.val
  let y := ((c.set addr dest).write dest (zmodEquivFin _ (step.geometry.offset v)).val).set cursor
    (v.val + 1)
  have af := space.offsets.of_le (Nat.add_le_add_left v.isLt.le _)
  have vf := space.offsets.of_le (show v.val + 1 ≤ T.offsets + n by have := v.isLt; omega)
  have write : ExecWithin w save c y 3 := by
    apply WP.execWithin
    wram_exec [save, off, cv, inc, word, af, vf]
    rfl
  refine ⟨y, (rows.seq (prep.seq (rc.seq write))).mono (by dsimp [visitTime, len]; omega),
    ?_, rfl, ?_, ?_⟩
  · intro i pos h
    have ne : inputs i ≠ cursor := fun e => by
      have eq := congrArg Fin.val e
      change i.val = 0 at eq
      omega
    have na : inputs i ≠ addr := fun e => by
      have eq := congrArg Fin.val e
      change i.val = 10 at eq
      omega
    exact (show y.regs (inputs i) = c.regs (inputs i) by wram_simp [y, ne, na]).trans
      ((restored i h).trans (cfg i pos h))
  · change Function.update c.mem dest _ dest = _
    exact Function.update_self ..
  · intro z hz h
    change Function.update c.mem dest _ z = _
    rw [Function.update_of_ne hz, cm]
    exact outside z h

/-- The offset table starts beyond the directed graph and ends before the scratch row. -/
structure Layout (T : Arrays) (n j base : ℕ) : Prop where
  targets : T.targets + n * 2 ^ j ≤ T.offsets
  inverse : T.inverse + n * 2 ^ j ≤ T.offsets
  shifts : T.shifts + n * 2 ^ j ≤ T.offsets
  offsets : T.offsets + n ≤ base

/-- From the actual forward and inverse graph arrays, one native program fills all the
offsets used by this summand. Its clock is linear in the base count at a fixed degree. -/
theorem exec (space : NativeEntry.Space T n j r w) (layout : Layout T n j base)
    (room : Fits w (base + length (2 ^ j))) (mem : ℕ → ℕ) (graph : Graph A T mem) :
    ∃ y, ExecWithin w (code j) (initial T n j base mem) y (n * (visitTime j + 2) + 2) ∧
      (∀ v : Fin n, y.mem (T.offsets + v.val) = (zmodEquivFin _ (step.geometry.offset v)).val) ∧
      ∀ z, (z < T.offsets ∨ T.offsets + n ≤ z) → (z < base ∨ base + length (2 ^ j) ≤ z) →
        y.mem z = mem z := by
  have lo := layout.offsets
  have bound : T.offsets ≤ base := by omega
  have parent : NativeRow.Before T n j base := ⟨layout.targets.trans bound,
    layout.inverse.trans bound, layout.shifts.trans bound, lo⟩
  let inv (k : ℕ) (x : Data 23) := Config T n j base x ∧ Graph A T x.mem ∧
    (∀ u : Fin n, u.val < k →
      x.mem (T.offsets + u.val) = (zmodEquivFin _ (step.geometry.offset u)).val) ∧
    ∀ z, (z < T.offsets ∨ T.offsets + n ≤ z) → (z < base ∨ base + length (2 ^ j) ≤ z) →
      x.mem z = mem z
  have start : inv 0 (initial T n j base mem) :=
    ⟨fun _ _ _ => rfl, graph, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ => rfl⟩
  have body (x : Data 23) (valid : inv (x.regs cursor) x) (go : x.regs cursor < n) :
      ∃ y, ExecWithin w (visit j) x y (visitTime j) ∧ inv (x.regs cursor + 1) y ∧
        y.regs cursor = x.regs cursor + 1 := by
    obtain ⟨cfg, gx, previous, frame⟩ := valid
    let v : Fin n := ⟨x.regs cursor, go⟩
    obtain ⟨y, run, cy, idx, word, outside⟩ := visit_exec step space parent room x cfg v rfl gx
      (fun u hu => previous u hu)
    have gy := Graph.of_agree (base := T.offsets) (fun z hz =>
      outside z (by omega) (.inl (hz.trans_le bound)))
      layout.targets layout.inverse layout.shifts gx
    refine ⟨y, run, ⟨cy, gy, fun u hu => ?_, fun z hz hs => ?_⟩, idx⟩
    · by_cases h : u = v
      · exact h ▸ word
      · have ne : u.val ≠ v.val := fun e => h (Fin.ext e)
        have lu := u.isLt
        rw [outside _ (by omega) (.inl (by omega))]
        exact previous u (by change u.val ≠ x.regs cursor at ne; omega)
    · exact (outside z (by omega) hs).trans (frame z hz hs)
  obtain ⟨y, run, ⟨_, _, words, frame⟩, _⟩ := ExecWithin.loop_count
    (index := cursor) (limit := count) (N := n) (x := initial T n j base mem) inv
    (fun _ ok => ok.1 14 (by decide) (.inr (by decide))) body (Nat.zero_le _) start
  exact ⟨y, run, fun v => words v v.isLt, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeOffsets

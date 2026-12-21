/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementScans
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotRecord
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.Call

/-!
# Producing all child-arc records from the selected supply widths

A complete pass over the dense slot enumeration materializes both retained and padding arcs.
The proof relates the width column to the actual numbered child network through the slot
bijection. Scratch storage is six words per child arc and leaves the input tables intact.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeSlotTable

open WordRAM Geometry SixPartyLayout

private abbrev bank : Fin 28 → Fin 39 := Fin.castAdd 11
private abbrev index : Fin 39 := 28
private abbrev count : Fin 39 := 29
private abbrev real : Fin 39 := 30
private abbrev stride : Fin 39 := 31
private abbrev gapSize : Fin 39 := 32
private abbrev counts : Fin 39 := 33
private abbrev widths : Fin 39 := 34
private abbrev tb : Fin 39 := 35
private abbrev layout : Fin 39 := 36
private abbrev ptr : Fin 39 := 37
private abbrev one : Fin 39 := 38

private abbrev r0 : Fin 39 := 0
private abbrev r1 : Fin 39 := 1
private abbrev r2 : Fin 39 := 2
private abbrev r3 : Fin 39 := 3
private abbrev r4 : Fin 39 := 4
private abbrev r13 : Fin 39 := 13
private abbrev r16 : Fin 39 := 16
private abbrev r17 : Fin 39 := 17
private abbrev flag : Fin 39 := 5
private abbrev owner : Fin 39 := 6
private abbrev col : Fin 39 := 7
private abbrev part : Fin 39 := 8
private abbrev off : Fin 39 := 26
private abbrev len : Fin 39 := 27

private def init : Code .exact 39 := ram_exact[index ← #0; one ← #1]
private def prepare : Code .exact 39 :=
  ram_exact[r0 ← index; r1 ← real; r2 ← stride; r3 ← gapSize; r4 ← counts;
    r13 ← widths; r16 ← tb; r17 ← layout]
private def store : Code .exact 39 :=
  ram_exact[*ptr ← flag; ptr ← ptr + one; *ptr ← owner; ptr ← ptr + one;
    *ptr ← col; ptr ← ptr + one; *ptr ← part; ptr ← ptr + one;
    *ptr ← off; ptr ← ptr + one; *ptr ← len; ptr ← ptr + one; index ← index + one]
private def visit : Code .exact 39 := .seq prepare (.seq (NativeSlotRecord.code.rename bank) store)

/-- Scan the complete retained and padding slot table at fixed register width. -/
def code : Code .exact 39 := .seq init (.loop (.lt index count) visit)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "cols" => cutCounts (2 ^ j) out step.layout
local notation "gap" => out - physicalDegree (2 ^ j) out step.layout
local notation "cutsPer" => (∑ c, cols c)
local notation "rows" => (M * cutsPer + V * gap)

/-- Public register arguments for one of the two possible layout branches. -/
@[expose] def arguments (n j r out : ℕ) (first : Bool) (wb table dst : ℕ) : Fin 39 → ℕ :=
  let m := bundleCount n j r * (3 * quarter (2 ^ j))
  let stride := ∑ c, cutCounts (2 ^ j) out first c
  let paddingCount := out - physicalDegree (2 ^ j) out first
  let size := m * stride + (n * 2 ^ tagBits (2 ^ j) * 2 ^ r) * paddingCount
  let args : Fin 9 → ℕ := ![size, m * stride, stride, paddingCount, table + first.toNat * 8,
    wb, table, first.toNat, dst]
  fun i => if h : i.val - 29 < 9 then args ⟨i.val - 29, h⟩ else 0

/-- Register arguments for the selected shrinking term, with the caller's current memory. -/
@[expose] def initial (wb table dst : ℕ) (mem : ℕ → ℕ) : Data 39 :=
  ⟨arguments n j r out step.layout wb table dst, mem⟩

/-- The fixed linear scan produces exactly one complete record for every child arc. -/
theorem exec {K : Type} [CommSemiring K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    {w wb table dst : ℕ} (mem : ℕ → ℕ)
    (supplies : ∀ (i : Fin M) (c : Fin 8), mem (wb + (i.val * 8 + c.val)) =
      term.width (step.motifAt i) (supplyOrder c))
    (countsAt : ∀ c : Fin 8, mem (table + step.layout.toNat * 8 + c.val) = cols c)
    (oldEnd : wb + M * 8 ≤ dst) (tableEnd : table + step.layout.toNat * 8 + 8 ≤ dst)
    (space : Fits w (dst + rows * 6)) (perFit : Fits w cutsPer)
    (wordFit : ∀ m e, Fits w (term.width m e)) :
    ∃ y, ExecWithin w code (initial step wb table dst mem) y (106 * rows + 4) ∧
      (∀ a (c : Fin 6), y.mem (dst + (step.slotRow.symm a).val * 6 + c.val) =
        NativeSlotRecord.fields step term.width a c) ∧
      ∀ k, k < dst ∨ dst + rows * 6 ≤ k → y.mem k = mem k := by
  let x := initial step wb table dst mem
  let f (i : Fin rows) := NativeSlotRecord.fields step term.width (step.slotRow i)
  let cfg (z : Data 39) := ∀ k : Fin 39, 29 ≤ k.val → k.val ≤ 36 → z.regs k = x.regs k
  let inv (z : Data 39) := cfg z ∧ z.regs one = 1 ∧ z.regs ptr = dst + z.regs index * 6
  have unit := space.of_le (show 1 ≤ dst + rows * 6 by omega)
  have ready : ∃ z, ExecWithin w init x z 2 ∧ inv z ∧ z.regs index = 0 ∧ z.mem = mem := by
    wram_exec [init, unit]
    refine ⟨⟨?_, rfl, ?_⟩, rfl, rfl⟩
    · intro k a b
      have hn : k ≠ one := fun h => by subst k; change 38 ≤ 36 at b; omega
      have hx : k ≠ index := fun h => by subst k; change 29 ≤ 28 at a; omega
      simp only [Data.set, Function.update_of_ne hn, Function.update_of_ne hx]
    · change dst = dst + 0 * 6; omega
  obtain ⟨a, initRun, valid, begun, input⟩ := ready
  obtain ⟨y, run, saved, frame⟩ := ExecWithin.loop_writeWords (ticks := 104) visit index count
    a dst mem f inv valid begun input (fun _ ok => ok.1 _ (by decide) (by decide)) (by
      intro z ok frame more
      obtain ⟨params, u1, cursor⟩ := ok
      let i : Fin rows := ⟨z.regs index, more⟩
      let dest := dst + i.val * 6
      obtain ⟨b, pre, data, r0v, r1v, r2v, r3v, r4v, r13v, r16v, r17v⟩ :
          ∃ b, ExecWithin w prepare z b 8 ∧ b.mem = z.mem ∧
            b.regs r0 = i.val ∧ b.regs r1 = M * cutsPer ∧ b.regs r2 = cutsPer ∧ b.regs r3 = gap ∧
            b.regs r4 = table + step.layout.toNat * 8 ∧ b.regs r13 = wb ∧
            b.regs r16 = table ∧ b.regs r17 = step.layout.toNat := by
        wram_exec [prepare]
        exact ⟨rfl, rfl, params _ (by decide) (by decide), params _ (by decide) (by decide),
          params _ (by decide) (by decide), params _ (by decide) (by decide),
          params _ (by decide) (by decide), params _ (by decide) (by decide),
          params _ (by decide) (by decide)⟩
      have supply (t : Fin M) (c : Fin 8) : b.mem (wb + (t.val * 8 + c.val)) =
          term.width (step.motifAt t) (supplyOrder c) := by
        apply (congrFun data _).trans ((frame _ (.inl ?_)).trans (supplies t c))
        have := t.isLt; have := c.isLt; omega
      have publicCount (c : Fin 8) : b.mem (table + step.layout.toNat * 8 + c.val) = cols c := by
        apply (congrFun data _).trans ((frame _ (.inl ?_)).trans (countsAt c))
        have := c.isLt; omega
      have key := congrArg Fin.val (step.slotRow.symm_apply_apply i)
      have fitKey := space.of_le (show i.val ≤ dst + rows * 6 by have := i.isLt; omega)
      have query := NativeSlotRecord.exec step N term (step.slotRow i) (b.comap bank)
        (r0v.trans key.symm) r1v r2v r3v r4v r13v r16v r17v supply publicCount
        (key.symm ▸ fitKey) perFit (space.of_le (tableEnd.trans (Nat.le_add_right ..)))
        (space.of_le (oldEnd.trans (Nat.le_add_right ..))) wordFit
      obtain ⟨t, run, ⟨sm, vals⟩, leave⟩ :=
        ExecWithin.rename_post (Fin.castAdd_injective 28 11) query
      have stable (k : Fin 39) (hk : 28 ≤ k.val) : t.regs k = z.regs k :=
        (leave _ (fun j eq => by
          have h := congrArg Fin.val eq; change j.val = k.val at h; omega)).trans
          (pre.regs_eq (Code.preserves_of_preservesAllPred
            (P := fun r => 28 ≤ r.val) (by decide) k hk))
      have atPtr := (stable ptr (by decide)).trans cursor
      have atOne := (stable one (by decide)).trans u1
      have atIndex := stable index (by decide)
      have room (v : ℕ) (hv : v ≤ 6) : Fits w (dest + v) := by
        apply space.of_le
        have := i.isLt
        dsimp [dest]; omega
      have next := space.of_le (show z.regs index + 1 ≤ dst + rows * 6 by omega)
      let words := f i
      have v0 : t.regs flag = words 0 := vals 0
      have v1 : t.regs owner = words 1 := vals 1
      have v2 : t.regs col = words 2 := vals 2
      have v3 : t.regs part = words 3 := vals 3
      have v4 : t.regs off = words 4 := vals 4
      have v5 : t.regs len = words 5 := vals 5
      change t.regs ptr = dest at atPtr
      obtain ⟨y, tail, inc, addr, written⟩ : ∃ y, ExecWithin w store t y 13 ∧
          y.regs index = i.val + 1 ∧ y.regs ptr = dest + 6 ∧
          y.mem = writeWords t.mem dest words := by
        wram_exec [store, atPtr, atOne, atIndex, v0, v1, v2, v3, v4, v5, next,
          room 1 (by decide), room 2 (by decide), room 3 (by decide), room 4 (by decide),
          room 5 (by decide), room 6 (by decide)]
        exact ⟨rfl, rfl, rfl⟩
      have keep (k : Fin 39) (h : 29 ≤ k.val ∧ k.val ≤ 36 ∨ k = one) : y.regs k = z.regs k := by
        have hk : 28 ≤ k.val := by rcases h with h | rfl <;> first | omega | decide
        exact (tail.regs_eq (Code.preserves_of_preservesAllPred
          (P := fun k => 29 ≤ k.val ∧ k.val ≤ 36 ∨ k = one) (by decide) _ h)).trans (stable k hk)
      refine ⟨y, pre.seq (run.seq tail), ⟨fun k l h => (keep k (.inl ⟨l,h⟩)).trans (params k l h),
        (keep one (.inr rfl)).trans u1, ?_⟩, inc, ?_⟩
      · rw [inc, addr]
        dsimp [dest]
        omega
      · have same : t.mem = z.mem := sm.trans data
        rw [written, same, Nat.mul_comm 6])
  refine ⟨y, (initRun.seq run).mono (by omega), ?_, ?_⟩
  · intro slot c
    simpa only [f, Equiv.apply_symm_apply, Nat.mul_comm 6] using saved (step.slotRow.symm slot) c
  · rwa [Nat.mul_comm 6] at frame

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeSlotTable

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcComparison
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native rank query on the actual fixed-stride arc lists

Visit the original ordinal in every two-word bundle record, read its cached
comparison key, and count strictly smaller entries. The returned rank is the
position used by the weighted term.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeRank

open WordRAM ShrinkVertexStep Geometry Finset

private abbrev slice : Fin 10 := 0
private abbrev scores : Fin 10 := 1
private abbrev count : Fin 10 := 2
private abbrev wanted : Fin 10 := 3
private abbrev cursor : Fin 10 := 4
/-- Returned index in the ordered heavy and CD list. -/
abbrev rank : Fin 10 := 5
private abbrev ptr : Fin 10 := 6
private abbrev value : Fin 10 := 7
private abbrev one : Fin 10 := 8
private abbrev two : Fin 10 := 9

private def setup : Code .exact 10 := ram_exact[cursor ← #0; rank ← #0; one ← #1; two ← #2]

private def visit : Code .exact 10 :=
  ram_exact[ptr ← two * cursor; ptr ← slice + ptr; ptr ← ptr + one; value ← *ptr;
    ptr ← scores + value; value ← *ptr;
    if value < wanted then [rank ← rank + one] else [rank ← rank];
    cursor ← cursor + one]

/-- Scan one bundle of any runtime length. -/
def scan : Code .exact 10 := .seq setup (.loop (.lt cursor count) visit)

private def smaller (val : ℕ → ℕ) (k target : ℕ) :=
  ((range k).filter (fun h => val h < target)).card

private theorem smaller_succ (val : ℕ → ℕ) (k target : ℕ) :
    smaller val (k + 1) target = smaller val k target + if val k < target then 1 else 0 := by
  by_cases lt : val k < target <;> simp [smaller, range_add_one, filter_insert, lt]

private theorem smaller_le (val : ℕ → ℕ) (k target : ℕ) : smaller val k target ≤ k := by
  simpa [smaller] using (Finset.card_filter_le (range k) (fun h => val h < target))

/-- The loop counts exactly the smaller words reachable through the sorted arc ordinals. -/
theorem scan_exec {w base keys len arcs target : ℕ} (x : Data 10)
    (rb : x.regs 0 = base) (rk : x.regs 1 = keys) (rl : x.regs 2 = len)
    (rt : x.regs 3 = target) (row : ∀ i < len, x.mem (base + 2 * i + 1) < arcs)
    (room : Fits w (base + 2 * len)) (keyRoom : Fits w (keys + arcs)) (twoFits : Fits w 2)
    (words : ∀ u < arcs, Fits w (x.mem (keys + u))) :
    let f i := x.mem (keys + x.mem (base + 2 * i + 1))
    ∃ y, ExecWithin w scan x y (13 * len + 6) ∧ y.mem = x.mem ∧
      y.regs rank = ((range len).filter (fun i => f i < target)).card := by
  intro f
  let inv (k : ℕ) (v : Data 10) := v.regs slice = base ∧ v.regs scores = keys ∧ v.regs count = len ∧
    v.regs wanted = target ∧ v.regs one = 1 ∧ v.regs two = 2 ∧ v.mem = x.mem ∧
    v.regs rank = smaller f k target
  have oneFits := twoFits.of_le (by decide : 1 ≤ 2)
  have first : ∃ a, ExecWithin w setup x a 4 ∧ inv 0 a ∧ a.regs cursor = 0 := by
    wram_exec [setup, oneFits, twoFits]
    refine ⟨⟨rb, rk, rl, rt, rfl, rfl, rfl, ?_⟩, rfl⟩
    change 0 = smaller f 0 target
    simp [smaller]
  obtain ⟨a, init, start, idx⟩ := first
  have next (v : Data 10) (valid : inv (v.regs cursor) v) (hi : v.regs cursor < len) :
      ∃ y, ExecWithin w visit v y 11 ∧ inv (v.regs cursor + 1) y ∧
        y.regs cursor = v.regs cursor + 1 := by
    obtain ⟨rs, rscores, rc, rtarget, ro, rtwo, mem, prev⟩ := valid
    let i := v.regs cursor
    have ha := row i hi
    have fit (k : ℕ) (hk : k ≤ base + 2 * len) : Fits w k := room.of_le hk
    have raw := keyRoom.of_le (ha.le.trans (Nat.le_add_left _ _))
    have atKey := keyRoom.of_le (Nat.add_le_add_left ha.le keys)
    have fw := words _ ha
    have le := smaller_le f i target
    have read : v.mem (keys + x.mem (base + 2 * i + 1)) = f i := by rw [mem]
    by_cases lt : f i < target <;>
      wram_exec [visit, rs, rscores, rtarget, ro, rtwo, fit, atKey, raw,
        mem, read, fw, prev, lt, i, f]
    all_goals
      refine ⟨⟨rs, rscores, rc, rtarget, ro, rtwo, mem, ?_⟩, rfl⟩
      change _ = smaller f (i + 1) target
      rw [smaller_succ]
      simp only [lt, ↓reduceIte, Nat.add_zero]
      wram_simp [prev, ro, i, f]
  obtain ⟨y, loop, ⟨_, _, _, _, _, _, mem, value⟩, _⟩ := ExecWithin.loop_count
    (index := cursor) (limit := count) (N := len) (x := a) inv (fun _ h => h.2.2.1)
    next (by omega) (by rwa [idx])
  exact ⟨y, (init.seq loop).mono (by rw [idx, Nat.sub_zero]; omega), mem, value⟩

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Q" => quarter (2 ^ j)

/-- From the native sort's actual list and per-arc comparison words, return the offset of
the selected source in the weighted term's heavy-then-motif order. -/
theorem physical_exec {w table keys : ℕ} (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j)) (x : Data 10)
    (e : {u // step.arcGroup u = bundleNumber n j r b}) :
    let v := bundleNumber n j r b
    let len := 4 * Q
    let item := sourceAt step.arcGroup step.card_arcGroup v
    let base := table + 2 * (v.val * len)
    x.regs 0 = base → x.regs 1 = keys → x.regs 2 = len →
    x.regs 3 = step.recordComparison v e.val →
    (∀ h : Fin len, x.mem (table + 2 * (v.val * len + h.val) + 1) = (item h).val.val) →
    (∀ u : Fin (arcCount n j r), x.mem (keys + u.val) = step.recordComparison (step.arcGroup u) u) →
    (∀ u < arcCount n j r, Fits w (x.mem (keys + u))) →
    Fits w (base + 2 * len) → Fits w (keys + arcCount n j r) → Fits w 2 →
    ∃ y, ExecWithin w scan x y (13 * len + 6) ∧ y.mem = x.mem ∧
      y.regs rank = ((step.orderedBundle b).symm e).val := by
  intro v len item base rb rk rl rt rows cached words room keyRoom twoFits
  have row (h : Fin len) : x.mem (base + 2 * h.val + 1) = (item h).val.val := by
    simpa only [base, Nat.mul_add, ← Nat.add_assoc] using rows h
  let key := step.recordComparison v
  let i := (step.orderedBundle b).symm e
  let target := key e.val
  let f (h : ℕ) := x.mem (keys + x.mem (base + 2 * h + 1))
  have entry (h : Fin len) : f h.val = key (item h).val := by
    unfold f
    rw [row, cached, (item h).property]
  obtain ⟨y, run, mem, value⟩ := scan_exec x rb rk rl rt
    (fun h hi => (row ⟨h, hi⟩) ▸ (item ⟨h, hi⟩).val.isLt) room keyRoom twoFits words
  refine ⟨y, run, mem, value.trans ?_⟩
  have cnt := step.card_smaller_in_slice b i
  change Nat.card {h : Fin len // key (item h).val < key ((step.orderedBundle b) i).val} = _ at cnt
  rw [show (step.orderedBundle b) i = e from (step.orderedBundle b).apply_symm_apply e,
    Nat.card_eq_fintype_card, Fintype.card_subtype] at cnt
  change ((range len).filter (fun h => f h < target)).card = _
  have mapped : (univ : Finset (Fin len)).map Fin.valEmbedding = range len :=
    Fin.map_valEmbedding_univ.trans (Nat.Iio_eq_range _)
  rw [← mapped, filter_map, card_map]
  exact (congrArg Finset.card (filter_congr (fun h _ => by
    change f h.val < target ↔ key (item h).val < key e.val
    rw [entry]))).trans cnt

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeRank

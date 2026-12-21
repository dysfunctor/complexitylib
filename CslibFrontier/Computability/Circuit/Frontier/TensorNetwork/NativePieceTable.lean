/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBundlePieces
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBundlePieces
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Writing the motif descriptors of a complete shrinking level

The outer loop advances through the ordered input lists and the output tape in lockstep.
Each call uses the fixed balanced-piece writer with the original source widths.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieceTable

open WordRAM ShrinkVertexStep

private abbrev bank : Fin 16 → Fin 23 := Fin.castAdd 7
private abbrev input : Fin 23 := 0
private abbrev heavy : Fin 23 := 2
private abbrev output : Fin 23 := 15
private abbrev index : Fin 23 := 16
private abbrev limit : Fin 23 := 17
private abbrev listPtr : Fin 23 := 18
private abbrev dstPtr : Fin 23 := 19
private abbrev listStep : Fin 23 := 20
private abbrev dstStep : Fin 23 := 21
private abbrev one : Fin 23 := 22

private def init : Code .exact 23 := ram_exact[index ← #0; one ← #1;
  listStep ← #4; listStep ← listStep * heavy; dstStep ← #3; dstStep ← dstStep * listStep]
private def prepare : Code .exact 23 := ram_exact[input ← listPtr; output ← dstPtr]
private def bump : Code .exact 23 :=
  ram_exact[listPtr ← listPtr + listStep; dstPtr ← dstPtr + dstStep; index ← index + one]
private def body : Code .exact 23 := .seq prepare (.seq (NativePieces.code.rename bank) bump)

/-- Scan the bundle lists in storage order, writing every four-word motif descriptor. -/
def code : Code .exact 23 := .seq init (.loop (.lt index limit) body)

private structure Layout (count wb q : ℕ) (x : Data 23) : Prop where
  len : x.regs limit = count
  width : x.regs 1 = wb
  heavy : x.regs 2 = q
  inputStride : x.regs listStep = 4 * q
  outputStride : x.regs dstStep = 4 * (3 * q)
  unit : x.regs one = 1

/-- The level scan has linear overhead in the number of bundles. Input widths, input
lists, and all memory outside the output region are preserved. -/
theorem exec {w count table wb q dst arcs : ℕ} (x : Data 23)
    (ls : x.regs 18 = table) (ws : x.regs 1 = wb) (nr : x.regs 2 = q)
    (out : x.regs 19 = dst) (size : x.regs 17 = count)
    (ord : ∀ (v : Fin count) (k : ℕ), k < 4 * q →
      x.mem (table + v.val * (4 * q) + k) < arcs)
    (oldList : table + count * (4 * q) ≤ dst) (oldWidths : wb + arcs ≤ dst)
    (space : Fits w (dst + count * (4 * (3 * q)))) (num : Fits w count)
    (stride : Fits w (4 * (3 * q))) (four : Fits w 4)
    (total : ∀ v : Fin count, Fits w (heavyWidth x.mem wb (table + v.val * (4 * q)) q)) :
    ∃ y, ExecWithin w code x y (count * (8 * q + 25 * (3 * q) + 17) + 8) ∧
      (∀ (v : Fin count) (i : Fin (3 * q)) (c : Fin 4),
        y.mem (dst + v.val * (4 * (3 * q)) + 4 * i.val + c.val) =
          NativePieces.row x.mem (table + v.val * (4 * q)) wb q i c) ∧
      ∀ z, z < dst ∨ dst + count * (4 * (3 * q)) ≤ z → y.mem z = x.mem z := by
  let L := 4 * q
  let D := 4 * (3 * q)
  let ticks := 8 * q + 25 * (3 * q) + 10
  let inv (k : ℕ) (a : Data 23) := Layout count wb q a ∧
    a.regs listPtr = table + k * L ∧ a.regs dstPtr = dst + k * D ∧
    (∀ (v : Fin count), v.val < k → ∀ (i : Fin (3 * q)) (c : Fin 4),
      a.mem (dst + v.val * D + 4 * i.val + c.val) =
        NativePieces.row x.mem (table + v.val * L) wb q i c) ∧
    ∀ z, z < dst ∨ dst + k * D ≤ z → a.mem z = x.mem z
  have lf := stride.of_le (show 4 * q ≤ _ by omega)
  have di : Fits w (3 * (4 * q)) := by simpa only [Nat.mul_left_comm] using stride
  have first : ∃ a, ExecWithin w init x a 6 ∧ inv 0 a ∧ a.regs index = 0 := by
    wram_exec [init, nr, four, four.of_le (by decide : 1 ≤ 4), four.of_le (by decide : 3 ≤ 4),
      lf, di]
    refine ⟨⟨⟨size, ws, nr, rfl, by change 3 * (4 * q) = _; omega, rfl⟩,
      ?_, ?_, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩, rfl⟩
    · change x.regs 18 = table + 0 * L
      simpa using ls
    · change x.regs 19 = dst + 0 * D
      simpa using out
  obtain ⟨a, beginRun, ready, zero⟩ := first
  have advance (z : Data 23) (hz : inv (z.regs index) z) (more : z.regs index < count) :
      ∃ y, ExecWithin w body z y (2 + ticks + 3) ∧ inv (z.regs index + 1) y ∧
        y.regs index = z.regs index + 1 := by
    obtain ⟨cfg, pl, pd, prev, frame⟩ := hz
    let v : Fin count := ⟨z.regs index, more⟩
    let src := table + v.val * L
    let dst' := dst + v.val * D
    have inputEnd : src + L ≤ table + count * L := by
      have h := Nat.mul_le_mul_right L v.isLt
      dsimp only [src]; rw [Nat.succ_mul] at h; omega
    have outputEnd : dst' + D ≤ dst + count * D := by
      have h := Nat.mul_le_mul_right D v.isLt
      dsimp only [dst']; rw [Nat.succ_mul] at h; omega
    have away : dst ≤ dst' := Nat.le_add_right ..
    have read (k : ℕ) (hk : k < L) : z.mem (src + k) = x.mem (src + k) :=
      frame _ (.inl ((Nat.add_lt_add_left hk src).trans_le (inputEnd.trans oldList)))
    have widths (k : ℕ) (hk : k < L) : widthAt z.mem wb src k = widthAt x.mem wb src k := by
      unfold widthAt
      rw [read k hk, frame _ (.inl ((Nat.add_lt_add_left (ord v k hk) wb).trans_le oldWidths))]
    have mass : heavyWidth z.mem wb src q = heavyWidth x.mem wb src q :=
      Finset.sum_congr rfl fun k _ => widths _ (by have := k.isLt; dsimp [L]; omega)
    let b := (z.set 0 (z.regs listPtr)).set 15 (z.regs dstPtr)
    have prep : ExecWithin w prepare z b 2 := by
      wram_exec [prepare, b]
    have call := NativePieces.exec (b.comap bank) (ls := pl) (ws := cfg.width) (nr := cfg.heavy)
      (out := pd) (arcs := arcs) (fun k hk => (read k hk).trans_lt (ord v k hk))
      (inputEnd.trans (oldList.trans away)) (oldWidths.trans away) (space.of_le outputEnd)
      (four.of_le (by decide)) (mass ▸ total v)
    obtain ⟨s, run, ⟨rows, outside⟩, keep⟩ := ExecWithin.rename_post (Fin.castAdd_injective 16 7)
      call
    have high (k : Fin 23) (hi : 16 ≤ k.val := by decide) : s.regs k = b.regs k :=
      keep k (fun h eq => by have := congrArg Fin.val eq; change h.val = k.val at this; omega)
    have lo (k : Fin 23) (hi : k = 1 ∨ k = 2 := by decide) : s.regs k = b.regs k :=
      run.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun r => r = 1 ∨ r = 2) (by decide) k hi)
    have after : ∃ y, ExecWithin w bump s y 3 ∧ inv (v.val + 1) y ∧
        y.regs index = v.val + 1 := by
      have p : s.regs listPtr = src := (high listPtr).trans pl
      have d : s.regs dstPtr = dst' := (high dstPtr).trans pd
      have dl := (high listStep).trans cfg.inputStride
      have dd := (high dstStep).trans cfg.outputStride
      have unit := (high one).trans cfg.unit
      have idx : s.regs index = z.regs index := high index
      have srcFit := space.of_le ((inputEnd.trans oldList).trans (Nat.le_add_right ..))
      have dstFit := space.of_le outputEnd
      have next := num.of_le v.isLt
      wram_exec [bump, p, d, dl, dd, idx, unit, srcFit, dstFit, next]
      refine ⟨⟨⟨(high limit).trans cfg.len, (lo 1).trans cfg.width, (lo 2).trans cfg.heavy,
        dl, dd, unit⟩, ?_, ?_, ?_, ?_⟩, rfl⟩
      · change src + L = table + (v.val + 1) * L
        simp [src, Nat.succ_mul, Nat.add_assoc]
      · change dst' + D = dst + (v.val + 1) * D
        simp [dst', Nat.succ_mul, Nat.add_assoc]
      · intro u hu i c
        by_cases he : u = v
        · subst u
          apply (rows i c).trans
          change NativePieces.row z.mem src wb q i c = NativePieces.row x.mem src wb q i c
          unfold NativePieces.row
          have h : q + i.val < L := by have := i.isLt; dsimp [L]; omega
          rw [mass, read _ h, widths _ h]
        · have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hu) (mt Fin.ext he)
          have room := Nat.mul_le_mul_right D hlt
          rw [Nat.succ_mul] at room
          have hi := i.isLt
          have hc := c.isLt
          apply (outside _ (.inl ?_)).trans (prev u hlt i c)
          change dst + u.val * D + 4*i.val + c.val < dst + v.val * D
          have h : 4 * i.val + c.val < D := by dsimp [D]; omega
          omega
      · intro k hk
        change k < dst ∨ dst + (v.val + 1) * D ≤ k at hk
        rw [Nat.succ_mul, ← Nat.add_assoc] at hk
        exact (outside k (by change k < dst' ∨ dst' + D ≤ k; omega)).trans (frame k (by
          change k < dst ∨ dst' ≤ k
          omega))
    obtain ⟨y, tail, hy, inc⟩ := after
    exact ⟨y, (prep.seq (run.seq tail)).mono (by omega), hy, inc⟩
  obtain ⟨y, run, ⟨_, _, _, saved, frame⟩, _⟩ := ExecWithin.loop_count
    (index := index) (limit := limit) (N := count) (x := a) inv
    (fun _ h => h.1.len) advance (by rw [zero]; exact Nat.zero_le _) (by rwa [zero])
  refine ⟨y, (beginRun.seq run).mono ?_, fun v => saved v v.isLt, frame⟩
  rw [zero, Nat.sub_zero]
  dsimp only [ticks]
  exact le_of_eq (by ring)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieceTable

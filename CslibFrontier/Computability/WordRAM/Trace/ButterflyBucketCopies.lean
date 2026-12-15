/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Native cursor-zero carry-copy verification

At cursor zero the final ordinary row is on the stay buffer and all copies
of that row are on the flip buffer. A fixed native comparison loop reads
each physical carry bit and the corresponding bit of the final ordinary row.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCopies

open Layers SlotDirection

private abbrev cursor : Fin 10 := 0
private abbrev count : Fin 10 := 1
private abbrev span : Fin 10 := 2
private abbrev firstCopy : Fin 10 := 3
/-- Register holding the comparison source base. -/
abbrev finalRow : Fin 10 := 4
private abbrev one : Fin 10 := 5
/-- The carry comparison verdict. -/
abbrev verdict : Fin 10 := 6
private abbrev launched : Fin 10 := 7
private abbrev terminal : Fin 10 := 8

private def body : Code .exact 10 :=
  .seq (.op (.exactBin .mod terminal cursor span)) <|
  .seq (.op (.exactBin .add terminal finalRow terminal)) <|
  .seq (.op (.exactBin .add launched firstCopy cursor)) <|
  .seq (.op (.load terminal terminal)) <|
  .seq (.op (.load launched launched)) <|
  .seq (.branch (.eq launched terminal) (.op (.copy verdict verdict)) (.op (.const verdict 0)))
    (.op (.exactBin .add cursor cursor one))

/-- Scan the densely addressed carry vector against repeated copies of one word. -/
def code : Code .exact 10 := .loop (.lt cursor count) body

/-- Native runtime arguments, with an accepting empty prefix. -/
@[expose] def initial (length width carry last : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![0, length, width, carry, last, 1, 1, 0, 0, 0], mem⟩

/-- Installing a new comparison source preserves every other argument register. -/
theorem initial_set_finalRow (length width carry before after : ℕ) (mem : ℕ → ℕ) :
    (initial length width carry before mem).set finalRow after =
      initial length width carry after mem := by
  apply Data.ext
  · funext j
    fin_cases j <;> rfl
  · rfl

private theorem step_exec {w i width carry last : ℕ} (x : Data 10)
    (hi : x.regs cursor = i) (hw : x.regs span = width)
    (hcarry : x.regs firstCopy = carry) (hl : x.regs finalRow = last) (hone : x.regs one = 1)
    (hpos : 0 < width) (fi : Fits w (i + 1)) (fa : Fits w (carry + i))
    (fb : Fits w (last + i % width)) :
    ∃ y, ExecWithin w body x y 9 ∧ y.mem = x.mem ∧ y.regs cursor = i + 1 ∧
      y.regs verdict =
        if x.mem (carry + i) = x.mem (last + i % width) then x.regs verdict else 0 := by
  have fr := fi.of_le (Nat.mod_le i width |>.trans (Nat.le_succ i))
  wram_exec [body, hi, hw, hcarry, hl, hone, hpos, fi, fa, fb, fr, fits_zero w] <;>
    wram_simp [hc]

/-- A read-only scan starts with an accepting verdict and clears it on the first failed
test. The final verdict therefore checks every visited index. -/
theorem check_all {r w count ticks : ℕ} {index limit verdict : Fin r}
    {body : Code .exact r} (fixed : Data r → Prop)
    (test : (ℕ → ℕ) → ℕ → Prop) [∀ m i, Decidable (test m i)]
    (x : Data r) (init : fixed x) (start : x.regs index = 0) (accept : x.regs verdict = 1)
    (size : ∀ s, fixed s → s.regs limit = count)
    (keep : ∀ {s t}, fixed s → ExecWithin w body s t ticks → fixed t)
    (advance : ∀ s, fixed s → s.regs index < count →
      ∃ t, ExecWithin w body s t ticks ∧ t.mem = s.mem ∧ t.regs index = s.regs index + 1 ∧
        t.regs verdict = if test s.mem (s.regs index)
          then s.regs verdict else 0) :
    ∃ y, ExecWithin w (.loop (.lt index limit) body) x y ((ticks + 2) * count + 2) ∧
      y.mem = x.mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ ∀ i < count, test x.mem i) := by
  let P (j : ℕ) (y : Data r) := fixed y ∧ y.mem = x.mem ∧ y.regs verdict ≤ 1 ∧
    (y.regs verdict = 1 ↔ ∀ k < j, test x.mem k)
  obtain ⟨y, run, ⟨_, hm, hb, hv⟩, _⟩ := ExecWithin.loop_count
    (index := index) (limit := limit) (body := body) (x := x) (T := ticks)
    P (fun s h => size s h.1) (by
      rintro s ⟨hs, hmem, bound, checked⟩ hi
      obtain ⟨t, ht, htm, inc, result⟩ := advance s hs hi
      rw [hmem] at result
      refine ⟨t, ht, ⟨keep hs ht, htm.trans hmem, ?_, ?_⟩, inc⟩
      · rw [result]
        split
        · exact bound
        · exact Nat.zero_le _
      · rw [result, Nat.forall_lt_succ_right]
        split <;> rename_i bit <;> simp [bit, checked])
    (by simp [start]) ⟨init, rfl, accept.le, by simp [start, accept]⟩
  rw [start, Nat.sub_zero, Nat.mul_comm count] at run
  exact ⟨y, run, hm, hb, hv⟩

/-- The loop makes exactly one comparison for each carry bit and preserves all memory. -/
theorem exec {w length width carry last : ℕ} (mem : ℕ → ℕ) (hpos : 0 < width)
    (hCarry : Fits w (carry + length)) (hLast : Fits w (last + width)) :
    ∃ y, ExecWithin w code (initial length width carry last mem) y (11 * length + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ ∀ i < length, mem (carry + i) = mem (last + i % width)) := by
  let fixed (x : Data 10) := x.regs count = length ∧ x.regs span = width ∧
    x.regs firstCopy = carry ∧ x.regs finalRow = last ∧ x.regs one = 1
  refine check_all (index := cursor) (limit := count) (verdict := verdict)
    (body := body) (count := length) (ticks := 9) fixed
    (fun m i => m (carry + i) = m (last + i % width)) (initial length width carry last mem)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ h => h.1) ?_ ?_
  · rintro z y ⟨zc, zw, zf, zl, zo⟩ he
    exact ⟨(he.regs_eq (by decide)).trans zc, (he.regs_eq (by decide)).trans zw,
      (he.regs_eq (by decide)).trans zf, (he.regs_eq (by decide)).trans zl,
      (he.regs_eq (by decide)).trans zo⟩
  · rintro z ⟨_, zw, zf, zl, zo⟩ hi
    have hm := Nat.mod_lt (z.regs cursor) hpos
    exact step_exec z rfl zw zf zl zo hpos (hCarry.of_le (by omega))
      (hCarry.of_le (by omega)) (hLast.of_le (by omega))

/-- The physical lane is the high part of the row address. -/
theorem coordinates_lane {h low : ℕ} (x : Fin (2 ^ (h + low))) :
    ((Batcher.coordinates h low x).1).val = x.val / 2 ^ low := rfl

/-- The final ordinary row resides in the stay buffer at cursor zero. -/
theorem terminal_side {h low side width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (c : Fin h) (b : Fin (side + width)) :
    ((Neighbors.mask (Stationary.schedule side (Batcher.schedule key h low))
      (.inl (Fin.last ((h + low) * (h + low)), Neighbors.last low, b))).val).testBit c.val =
        false := by
  have hd : 0 < h + low := by have := c.isLt; omega
  have hz : Batcher.displacement (h + low) ((h + low) * (h + low)) = 0 := by
    apply Fin.ext
    simp only [Batcher.displacement, Nat.mul_div_left _ hd, lt_self_iff_false, and_false,
      ↓reduceDIte, Fin.val_zero]
  simp only [Neighbors.mask, Stationary.schedule, Batcher.schedule, Fin.val_last, hz,
    coordinates_lane, Fin.val_zero, Nat.zero_div, Nat.zero_testBit]

/-- Every carry copy is on the flip side at cursor zero. -/
theorem carry_side {h low side width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (c : Fin h) (hc : c.val = 0) (j : Fin h) (b : Fin (side + width)) :
    ((Neighbors.mask (Stationary.schedule side (Batcher.schedule key h low))
      (.inr (j, b))).val).testBit c.val = true := by
  simp only [Neighbors.mask, rowMask, hc, Nat.testBit_two_pow_sub_one, Nat.zero_lt_succ,
    decide_true]

private theorem terminal_ordinal {h low width : ℕ} (b : Fin width) :
    ordinal (h := h) (low := low) (.inl (Fin.last ((h + low) * (h + low)),
      Neighbors.last low, b)) = (cells h low - 1) * width + b.val := by
  have hIndex : (h + low) * (h + low) * 2 ^ low + (2 ^ low - 1) = cells h low - 1 := by
    simp only [cells, Nat.add_mul, Nat.one_mul]
    have := Nat.two_pow_pos low
    omega
  simp only [ordinal, Fin.val_last, Neighbors.last, hIndex]

/-- The circuit-network carry-copy clause follows from one execution on the same
four port buffers as the physical relay checker. No extracted row array is needed. -/
theorem physical_exec {w h low side width base : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (c : Fin h) (hc : c.val = 0) (mem : ℕ → ℕ) (hw : 0 < side + width)
    (out : Bool → Neighbors.Slot h low (side + width) ((h + low) * (h + low)) → Bool) :
    let W := side + width
    let L := RelayScan.physical c low W base
    let carry := L.outBase true + cells h low * W
    let last := L.outBase false + (cells h low - 1) * W
    let launch := Butterfly.selected (Neighbors.mask (Stationary.schedule side
      (Batcher.schedule key h low))) c out
    Fits w (base + 2 * L.slots + 1) →
      (∀ b s, mem (L.outBase b + ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin w code (initial (h * W) W carry last mem) y (11 * (h * W) + 2) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ ∀ (j : Fin h) (b : Fin W),
          launch (.inr (j, b)) = launch (.inl (Fin.last ((h + low) * (h + low)),
            Neighbors.last low, b))) := by
  intro W L carry last launch room read
  have hCells : 0 < cells h low := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  have hCarry : Fits w (carry + h * W) := room.of_le (by
    change base + 1 * ((cells h low + h) * W) + cells h low * W + h * W ≤ _
    simp only [Nat.one_mul, Nat.add_assoc]
    rw [← Nat.add_mul (cells h low) h W]
    change _ ≤ base + 2 * ((cells h low + h) * W) + 1
    omega)
  have hLast : Fits w (last + W) := room.of_le (by
    have he : (cells h low - 1) * W + W = cells h low * W := by
      have he : cells h low - 1 + 1 = cells h low :=
        Nat.sub_add_cancel (Nat.succ_le_of_lt hCells)
      simpa only [Nat.add_mul, Nat.one_mul] using congrArg (· * W) he
    change base + 0 * ((cells h low + h) * W) + (cells h low - 1) * W + W ≤
      base + 2 * ((cells h low + h) * W) + 1
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_assoc, he, Nat.add_mul]
    omega)
  have carryWord (j : Fin h) (b : Fin W) :
      mem (carry + (j.val * W + b.val)) = (launch (.inr (j, b))).toNat := by
    simp only [launch, Butterfly.selected, carry_side key c hc]
    rw [← read true (.inr (j, b))]
    simp only [ordinal, carry, W, Nat.add_mul, Nat.add_assoc]
  have lastWord (b : Fin W) :
      mem (last + b.val) = (launch (.inl (Fin.last ((h + low) * (h + low)),
        Neighbors.last low, b))).toNat := by
    simp only [launch, Butterfly.selected, terminal_side key c]
    rw [← read false (.inl (Fin.last ((h + low) * (h + low)), Neighbors.last low, b)),
      terminal_ordinal]
    exact congrArg mem (Nat.add_assoc _ _ _)
  have carryIndex (i : ℕ) (hi : i < h * W) :
      ∃ j : Fin h, ∃ b : Fin W, i = j.val * W + b.val := by
    have hj : i / W < h := (Nat.div_lt_iff_lt_mul hw).mpr hi
    refine ⟨⟨i / W, hj⟩, ⟨i % W, Nat.mod_lt _ hw⟩, ?_⟩
    rw [Nat.mul_comm (i / W), Nat.add_comm, Nat.mod_add_div]
  obtain ⟨y, he, hm, hb, hv⟩ := exec mem hw hCarry hLast
  refine ⟨y, he, hm, hb, hv.trans ?_⟩
  have step (j : Fin h) (b : Fin W) :
      mem (carry + (j.val * W + b.val)) = mem (last + (j.val * W + b.val) % W) ↔
        launch (.inr (j, b)) = launch
          (.inl (Fin.last ((h + low) * (h + low)), Neighbors.last low, b)) := by
    have hmod : (j.val * W + b.val) % W = b.val := by
      rw [Nat.mul_comm j.val W, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    rw [hmod, carryWord, lastWord]
    cases launch (.inr (j, b)) <;>
      cases launch (.inl (Fin.last ((h + low) * (h + low)), Neighbors.last low, b)) <;> decide
  constructor
  · intro hall j b
    apply (step j b).mp
    apply hall
    calc
      j.val * W + b.val < (j.val + 1) * W := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left b.isLt _
      _ ≤ h * W := Nat.mul_le_mul_right W j.isLt
  · intro hall i hi
    obtain ⟨j, b, rfl⟩ := carryIndex i hi
    exact (step j b).mpr (hall j b)

private abbrev paddingBank : Fin 25 → Fin 35 := Fin.castAdd 10
private abbrev copyBank : Fin 10 → Fin 35 := Fin.natAdd 25

private def joinCode : Code .exact 35 :=
  .branch (.eq (paddingBank 19) (copyBank one)) (.op (.copy (copyBank verdict) (copyBank verdict)))
    (.op (.const (copyBank verdict) 0))

/-- One fixed program checks the padding and the carry copies of the physical bucket. -/
def launchCode : Code .exact 35 :=
  .seq (RelayScan.code.rename paddingBank) (.seq (code.rename copyBank) joinCode)

/-- Output register of the composed read-only scan. -/
def launchVerdict : Fin 35 := copyBank verdict

/-- The two scans start from disjoint register banks and share their physical port buffers. -/
@[expose] def launchInput (L : RelayScan.Layout) (length carry last : ℕ) (mem : ℕ → ℕ) : Data 35 :=
  ⟨fun i => Fin.addCases (m := 25) (n := 10) (RelayScan.initial L mem).regs
    (initial length L.width carry last mem).regs i, mem⟩

/-- Fixed cursor-zero prefix of the weighted verifier. It checks the real port padding
and the actual last-row copy conjunct of the neighboring schedule. -/
theorem launch_exec {w h low side width base : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (v : Position h) (hv : v.1.val = 0) (mem : ℕ → ℕ)
    (hw : 0 < side + width)
    (out inc : Bool → Neighbors.Slot h low (side + width) ((h + low) * (h + low)) → Bool) :
    let W := side + width
    let L := RelayScan.physical v.1 low W base
    let carry := L.outBase true + cells h low * W
    let last := L.outBase false + (cells h low - 1) * W
    let p := Stationary.schedule side (Batcher.schedule key h low)
    let launch := Butterfly.selected (Neighbors.mask p) v.1 out
    Fits w (base + 4 * L.slots + 2 * (h + low)) →
      (∀ b s, mem (L.outBase b + ordinal s) = (out b s).toNat) →
      (∀ b s, mem (L.incBase b + ordinal s) = (inc b s).toNat) →
      ∃ y, ExecWithin w launchCode (launchInput L (h * W) carry last mem) y
          (55 * L.slots + 11 * (h * W) + 7) ∧
        y.mem = mem ∧ y.regs launchVerdict ≤ 1 ∧
        (y.regs launchVerdict = 1 ↔ Butterfly.checks (Neighbors.mask p) (fun _ _ => true) v
          out inc ∧ ∀ (j : Fin h) (b : Fin W),
            launch (.inr (j, b)) = launch (.inl (Fin.last ((h + low) * (h + low)),
              Neighbors.last low, b))) := by
  intro W L carry last p launch room ho hi
  let x := launchInput L (h * W) carry last mem
  have hvPos : 0 < h + low := by have := v.1.isLt; omega
  have hroom : Fits w (base + 2 * L.slots + 1) := room.of_le (by omega)
  obtain ⟨a, ha, hma, hva⟩ := RelayScan.physical_exec (w := w) (base := base) key v mem hw
    out inc room ho hi
  obtain ⟨b, hb, hmb, hBit, hvb⟩ := physical_exec (w := w) (base := base) key v.1 hv mem hw
    out hroom ho
  let u := a.extend paddingBank x
  let z := b.extend copyBank u
  have hPadIn : x.comap paddingBank = RelayScan.initial L mem := by
    apply Data.ext
    · funext i
      simp only [x, launchInput, Data.comap_regs, Fin.addCases_left]
    · rfl
  have hDisjoint (i : Fin 25) (j : Fin 10) : paddingBank i ≠ copyBank j := by
    intro e
    have e' := congrArg Fin.val e
    change i.val = 25 + j.val at e'
    have := i.isLt
    omega
  have hCopyIn : u.comap copyBank = initial (h * W) W carry last mem := by
    apply Data.ext
    · funext i
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _
        (fun j => hDisjoint j i)]
      simp only [x, launchInput, Fin.addCases_right]
      rfl
    · exact hma
  have hPadInj : paddingBank.Injective := Fin.castAdd_injective _ _
  have hCopyInj : copyBank.Injective := Fin.natAdd_injective _ _
  have ra : ExecWithin w (RelayScan.code.rename paddingBank) x u (55 * L.slots + 2) :=
    (hPadIn.symm ▸ ha).rename hPadInj
  have rb : ExecWithin w (code.rename copyBank) u z (11 * (h * W) + 2) :=
    (hCopyIn.symm ▸ hb).rename hCopyInj
  have huPad : u.regs (paddingBank 19) = a.regs 19 :=
    congrArg (fun d : Data 25 => d.regs 19) (Data.comap_extend hPadInj a x)
  have hzPad : z.regs (paddingBank 19) = a.regs 19 :=
    (Data.extend_regs_of_forall_ne b u _ (fun j => (hDisjoint 19 j).symm)).trans huPad
  have hzCopy (i : Fin 10) : z.regs (copyBank i) = b.regs i :=
    congrArg (fun d : Data 10 => d.regs i) (Data.comap_extend hCopyInj b u)
  have hzOne : z.regs (copyBank one) = 1 :=
    (hzCopy one).trans ((hb.regs_eq (by decide)).trans rfl)
  have hTail :
      ∃ y, ExecWithin w joinCode z y 3 ∧ y.mem = mem ∧ y.regs launchVerdict ≤ 1 ∧
        (y.regs launchVerdict = 1 ↔ a.regs 19 = 1 ∧ b.regs verdict = 1) := by
    have hz := hzCopy verdict
    wram_exec [joinCode, hzPad, hzOne, fits_zero w] <;>
      wram_simp [launchVerdict, hz, hBit, hc, false_and] <;> exact hmb
  obtain ⟨y, hc, hm, hBit', he⟩ := hTail
  exact ⟨y, (ra.seq (rb.seq hc)).mono (by omega), hm, hBit', he.trans (and_congr hva hvb)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCopies

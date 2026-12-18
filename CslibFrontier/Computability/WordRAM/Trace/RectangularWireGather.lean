/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native gather of a consecutive interval from each row of a wire tape
-/

public section

namespace Cslib.WordRAM.RectangularWireGather

/-- Select consecutive columns from each source row into one contiguous destination tape. -/
structure Layout where
  /-- The first selected column in the first source row. -/
  source : ℕ
  /-- The number of source cells from one row to the next. -/
  pitch : ℕ
  /-- The number of selected columns per row. -/
  columns : ℕ
  /-- The number of source rows. -/
  rows : ℕ
  /-- The base of the compact output tape. -/
  target : ℕ

/-- Number of gathered wire references. -/
@[expose] def count (L : Layout) : ℕ := L.rows * L.columns

/-- Physical source cell of a gathered reference. -/
@[expose] def sourceAt (L : Layout) (i : ℕ) : ℕ :=
  L.source + (L.pitch * (i / L.columns) + i % L.columns)

/-- End of a span containing every source address. -/
@[expose] def sourceEnd (L : Layout) : ℕ := L.source + L.rows * L.pitch + L.columns

/-- The selected source span and the compact output occupy disjoint addresses. -/
@[expose] def Separated (L : Layout) : Prop :=
  L.target + count L ≤ L.source ∨ sourceEnd L ≤ L.target

private theorem source_range (L : Layout) (i : ℕ) (hi : i < count L) :
    L.source ≤ sourceAt L i ∧ sourceAt L i < sourceEnd L := by
  have hc : 0 < L.columns := by
    by_contra! h
    simp [count, show L.columns = 0 by omega] at hi
  have hr : i / L.columns < L.rows := (Nat.div_lt_iff_lt_mul hc).2 hi
  simp only [sourceAt, sourceEnd]
  stride_omega

private abbrev base : Fin 12 := 0
private abbrev pitch : Fin 12 := 1
private abbrev columns : Fin 12 := 2
private abbrev sourceCount : Fin 12 := 3
private abbrev target : Fin 12 := 4
private abbrev index : Fin 12 := 5
private abbrev one : Fin 12 := 6
private abbrev row : Fin 12 := 7
private abbrev column : Fin 12 := 8
private abbrev src : Fin 12 := 9
private abbrev dst : Fin 12 := 10
private abbrev value : Fin 12 := 11

private def op (f : BinOp) (d a b : Fin 12) : Code .exact 12 := .op (.exactBin f d a b)

private def step : Code .exact 12 :=
  .seq (op .div row index columns) <|
  .seq (op .mod column index columns) <|
  .seq (op .mul src pitch row) <|
  .seq (op .add src src column) <|
  .seq (op .add src base src) <|
  .seq (op .add dst target index) <|
  .seq (.op (.load value src)) <|
  .seq (.op (.store dst value)) (op .add index index one)

/-- Fixed native rectangular gather. -/
def code : Code .exact 12 := .loop (.lt index sourceCount) step

/-- Initialize native gather from the span bases and public dimensions. -/
def initial (L : Layout) (mem : ℕ → ℕ) : Data 12 :=
  ⟨![L.source, L.pitch, L.columns, count L, L.target, 0, 1, 0, 0, 0, 0, 0], mem⟩

private def State (x : Data 12) (L : Layout) (i : ℕ) : Prop :=
  x.regs base = L.source ∧ x.regs pitch = L.pitch ∧ x.regs columns = L.columns ∧
  x.regs sourceCount = count L ∧ x.regs target = L.target ∧ x.regs index = i ∧ x.regs one = 1

private theorem step_exec (w : ℕ) (L : Layout) (i : ℕ) (x : Data 12) (hx : State x L i)
    (hi : i < count L) (hf1 : Fits w 1) (hfPitch : Fits w L.pitch)
    (hfSrc : Fits w (sourceEnd L)) (hfDst : Fits w (L.target + count L))
    (hVal : Fits w (x.mem (sourceAt L i))) :
    ∃ y, Exec w step x y 9 ∧ State y L (i + 1) ∧
      y.mem = Function.update x.mem (L.target + i) (x.mem (sourceAt L i)) ∧
      ∀ r, Fits w (y.regs r) := by
  obtain ⟨hBase, hPitch, hColumns, hCount, hTarget, hIndex, hOne⟩ := hx
  have hc : 0 < L.columns := Nat.pos_of_ne_zero fun h => by simp [count, h] at hi
  obtain ⟨_, hSource⟩ := source_range L i hi
  dsimp only [sourceAt, sourceEnd] at hSource hfSrc
  have hrow : i / L.columns ≤ i := Nat.div_le_self _ _
  have hcol := Nat.mod_lt i hc
  wram_exec * [step, op]
  refine ⟨⟨hBase, hPitch, hColumns, hCount, hTarget, rfl, hOne⟩, rfl, ?_⟩
  intro r
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    wram_simp [hBase, hPitch, hColumns, hCount, hTarget, hOne]
    first | exact hfPitch | exact hf1 | exact hVal | fits

private theorem source_ne (L : Layout) (hSep : Separated L) {i j : ℕ}
    (hi : i < count L) (hj : j < count L) : sourceAt L i ≠ L.target + j := by
  obtain ⟨h₁, h₂⟩ := source_range L i hi
  rcases hSep with h | h <;> omega

private theorem suffix_exec (w : ℕ) (L : Layout) (n i : ℕ) (x : Data 12)
    (hx : State x L i) (hRegs : ∀ r, Fits w (x.regs r)) (hn : i + n = count L)
    (hSep : Separated L) (hf1 : Fits w 1) (hfPitch : Fits w L.pitch)
    (hfSrc : Fits w (sourceEnd L)) (hfDst : Fits w (L.target + count L))
    (hfMem : ∀ j, i ≤ j → j < count L → Fits w (x.mem (sourceAt L j))) :
    ∃ y, Exec w code x y (11 * n + 2) ∧
      (∀ j, i ≤ j → j < count L → y.mem (L.target + j) = x.mem (sourceAt L j)) ∧
      (∀ a, a < L.target + i ∨ L.target + count L ≤ a → y.mem a = x.mem a) ∧
      ∀ r, Fits w (y.regs r) := by
  have hp : x.regs index = i := hx.2.2.2.2.2.1
  have hCount : x.regs sourceCount = count L := hx.2.2.2.1
  induction n generalizing i x with
  | zero =>
    refine ⟨x, Exec.loop_exit ?_, fun j hLo hHi => ?_, fun _ _ => rfl, hRegs⟩
    · simp [Cond.Holds, hp, hCount, ← hn]
    · omega
  | succ n ih =>
    have hi : i < count L := by omega
    obtain ⟨z, hz, hzState, hzMem, hzRegs⟩ :=
      step_exec w L i x hx hi hf1 hfPitch hfSrc hfDst (hfMem i le_rfl hi)
    have hzMemFits : ∀ j, i + 1 ≤ j → j < count L → Fits w (z.mem (sourceAt L j)) := by
      intro j hLo hHi
      have hne := source_ne L hSep hHi hi
      rw [hzMem, Function.update_of_ne hne]
      exact hfMem j (by omega) hHi
    obtain ⟨y, hy, hImage, hFrame, hyRegs⟩ := ih (i + 1) z hzState hzRegs (by omega) hzMemFits
      hzState.2.2.2.2.2.1 hzState.2.2.2.1
    refine ⟨y, ?_, ?_, ?_, hyRegs⟩
    · rw [show 11 * (n + 1) + 2 = 9 + (11 * n + 2) + 2 by omega]
      exact Exec.loop_iter (by simpa [Cond.Holds, hp, hCount]) hz hy
    · intro j hLo hHi
      by_cases h : j = i
      · subst j
        rw [hFrame _ (.inl (by omega)), hzMem, Function.update_self]
      · have := source_ne L hSep hHi hi
        rw [hImage j (by omega) hHi, hzMem]
        update_simp
    · intro a ha
      rw [hFrame _ (ha.imp (by omega) id), hzMem]
      rcases ha with h | h <;> update_simp

/-- Every designated wire is gathered in exactly eleven instructions per output plus two for
loop exit. The gather frames every cell outside the compact destination and keeps all
registers and gathered output cells within `w` bits. -/
theorem code_exec (w : ℕ) (L : Layout) (mem : ℕ → ℕ) (hSep : Separated L)
    (hf1 : Fits w 1) (hfPitch : Fits w L.pitch)
    (hfSrc : Fits w (sourceEnd L)) (hfDst : Fits w (L.target + count L))
    (hfMem : ∀ i < count L, Fits w (mem (sourceAt L i))) :
    ∃ y, Exec w code (initial L mem) y (11 * count L + 2) ∧
      (∀ i < count L, y.mem (L.target + i) = mem (sourceAt L i)) ∧
      (∀ a, a < L.target ∨ L.target + count L ≤ a → y.mem a = mem a) ∧
      (∀ r, Fits w (y.regs r)) ∧
      ∀ i < count L, Fits w (y.mem (L.target + i)) := by
  have hs : State (initial L mem) L 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRegs : ∀ r, Fits w ((initial L mem).regs r) := by
    intro r
    match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      dsimp [initial, sourceEnd] at *
      first | exact hfPitch | exact hf1 | exact fits_zero w | fits
  obtain ⟨y, he, hImage, hFrame, hyRegs⟩ := suffix_exec w L (count L) 0 _ hs hRegs (Nat.zero_add _)
    hSep hf1 hfPitch hfSrc hfDst (fun j _ hj => hfMem j hj)
  refine ⟨y, he, fun i hi => hImage i (Nat.zero_le _) hi,
    fun a ha => hFrame a (by simpa only [Nat.add_zero] using ha), hyRegs, ?_⟩
  intro i hi
  rw [hImage i (Nat.zero_le _) hi]
  exact hfMem i hi

end Cslib.WordRAM.RectangularWireGather

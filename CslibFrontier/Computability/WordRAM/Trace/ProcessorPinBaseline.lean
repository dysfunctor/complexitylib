/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp

/-!
# Fixed native initialization of physical processor framing slots

A native loop repeats one literal prefix across the processor rectangle.
After the prefix it writes true delimiter tags paired with zero payload in the
reserved data positions, then writes false into the terminator and padding.
Each row contains only the positions below its width, even when the prefix or the
requested data region would extend farther. Checker baselines reserve no data pairs
and begin with false in every field following the header.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline

/-- One pinned prefix, an active region of tag/payload pairs, and trailing zero padding. -/
structure Layout where
  /-- Address of the literal prefix bits in memory. -/
  source : ℕ
  /-- Number of fixed prefix bits. -/
  prefixLen : ℕ
  /-- Base of the rectangular array of processor words. -/
  target : ℕ
  /-- Width of one processor word. -/
  width : ℕ
  /-- Number of words. -/
  count : ℕ
  /-- Number of payload positions to reserve after the prefix. -/
  data : ℕ

/-- Row-major rectangle size in single-bit memory words. -/
@[expose] def Layout.cells (L : Layout) : ℕ := L.count * L.width

/-- The prefix is copied literally. Data positions have true tags and a zero baseline,
and the terminator and padding are false. For a checker word the data count is zero. -/
@[expose] def Layout.field (L : Layout) (m : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < L.prefixLen then m (L.source + j)
  else if j < L.prefixLen + 2 * L.data then 1 - (j - L.prefixLen) % 2 else 0

private abbrev index : Fin 13 := 0
private abbrev stop : Fin 13 := 1
private abbrev width : Fin 13 := 2
private abbrev source : Fin 13 := 3
private abbrev pre : Fin 13 := 4
private abbrev dataEnd : Fin 13 := 5
private abbrev target : Fin 13 := 6
private abbrev one : Fin 13 := 7
private abbrev two : Fin 13 := 8
private abbrev zero : Fin 13 := 9
private abbrev slot : Fin 13 := 10
private abbrev address : Fin 13 := 11
private abbrev value : Fin 13 := 12

private def getSlot : Code .exact 13 := .op (.exactBin .mod slot index width)

private def copyPrefix : Code .exact 13 :=
  .seq (.op (.exactBin .add address source slot)) (.op (.load value address))

private def getTag : Code .exact 13 :=
  .seq (.op (.exactBin .sub address slot pre)) <|
    .seq (.op (.exactBin .mod address address two)) (.op (.exactBin .sub value one address))

private def getField : Code .exact 13 :=
  .branch (.lt slot pre) copyPrefix
    (.branch (.lt slot dataEnd) getTag (.op (.copy value zero)))

private def save : Code .exact 13 :=
  .seq (.op (.exactBin .add address target index)) <|
    .seq (.op (.store address value)) (.op (.exactBin .add index index one))

private def body : Code .exact 13 := .seq getSlot (.seq getField save)

/-- The same native code initializes checker headers and private processor frames. -/
def code : Code .exact 13 := .loop (.lt index stop) body

/-- Supply the reserved rectangle and the single literal prefix range to the fixed loop. -/
@[expose] def initial (L : Layout) (m : ℕ → ℕ) : Data 13 :=
  ⟨![0, L.cells, L.width, L.source, L.prefixLen, L.prefixLen + 2 * L.data, L.target,
    1, 2, 0, 0, 0, 0], m⟩

private structure Config (L : Layout) (x : Data 13) : Prop where
  stop_eq : x.regs stop = L.cells
  width_eq : x.regs width = L.width
  source_eq : x.regs source = L.source
  pre_eq : x.regs pre = L.prefixLen
  end_eq : x.regs dataEnd = L.prefixLen + 2 * L.data
  target_eq : x.regs target = L.target
  one_eq : x.regs one = 1
  two_eq : x.regs two = 2
  zero_eq : x.regs zero = 0

private theorem initial_config (L : Layout) (m : ℕ → ℕ) : Config L (initial L m) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def gotField (x : Data 13) (L : Layout) (j : ℕ) : Data 13 :=
  (if j < L.prefixLen then x.set address (L.source + j)
    else if j < L.prefixLen + 2 * L.data then x.set address ((j - L.prefixLen) % 2)
    else x).set value (L.field x.mem j)

private theorem gotFields_exec (w : ℕ) (L : Layout) (x : Data 13) (j : ℕ)
    (h : Config L x) (hj : x.regs slot = j) (hslot : Fits w j)
    (hpre : Fits w (L.source + L.prefixLen)) (h2 : Fits w 2) :
    ExecWithin w getField x (gotField x L j) 7 := by
  obtain ⟨_, _, hs, hp, he, _, h1, ht, hz⟩ := h
  by_cases hpre' : j < L.prefixLen
  · wram_exec [getField, copyPrefix, hj, hp, hs, hpre', (by fits : Fits w (L.source + j))]
    simp [gotField, Layout.field, hpre']
  · by_cases hdata : j < L.prefixLen + 2 * L.data
    · have hm : (j - L.prefixLen) % 2 < 2 := Nat.mod_lt _ (by decide)
      wram_exec [getField, getTag, hj, hp, he, h1, ht, hpre', hdata,
        (by fits : Fits w (j - L.prefixLen)), Nat.le_of_not_gt hpre', hm,
        (by fits : Fits w ((j - L.prefixLen) % 2)),
        (by fits : Fits w (1 - (j - L.prefixLen) % 2))]
      simp [gotField, Layout.field, hpre', hdata, Data.set_set]
    · wram_exec [getField, hj, hp, he, hz, hpre', hdata]
      simp [gotField, Layout.field, hpre', hdata]

private def advanced (x : Data 13) (L : Layout) (i b : ℕ) : Data 13 :=
  ((x.set address (L.target + i)).write (L.target + i) b).set index (i + 1)

private theorem save_exec (w : ℕ) (L : Layout) (x : Data 13) (i b : ℕ)
    (h1 : x.regs one = 1) (ht : x.regs target = L.target) (hi : x.regs index = i)
    (hb : x.regs value = b) (haddr : Fits w (L.target + i)) (hidx : Fits w (i + 1)) :
    Exec w save x (advanced x L i b) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [save, h1, ht, hi, hb, haddr, hidx]
  rfl

private theorem body_exec (w : ℕ) (L : Layout) (x : Data 13) (i : ℕ)
    (h : Config L x) (hi : x.regs index = i) (hw : 0 < L.width) (h2 : Fits w 2)
    (hpre : Fits w (L.source + L.prefixLen)) (hout : Fits w (L.target + i + 1)) :
    ∃ y, ExecWithin w body x y 11 ∧ Config L y ∧ y.regs index = i + 1 ∧
      y.regs slot = i % L.width ∧ y.regs address = L.target + i ∧
      y.regs value = L.field x.mem (i % L.width) ∧
      y.mem = Function.update x.mem (L.target + i) (L.field x.mem (i % L.width)) := by
  let j := i % L.width
  let a := x.set slot j
  let z := gotField a L j
  let b := L.field x.mem j
  have hmod := hout.of_le ((Nat.mod_le i L.width).trans (by omega))
  have ha : Exec w getSlot x a 1 := by
    refine WP.Exact.exec ?_
    wram_exec [getSlot, hi, h.width_eq, Nat.ne_of_gt hw, hmod]
    rfl
  have haCfg : Config L a := by
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
    constructor <;> wram_simp [a] <;> assumption
  have hz := gotFields_exec w L a j haCfg (Data.set_regs_self ..) hmod hpre h2
  have hz_reg (k : Fin 13) (ha : k ≠ address) (hv : k ≠ value) : z.regs k = a.regs k := by
    unfold z gotField
    split_ifs <;> wram_simp [ha, hv]
  have hkeep (k : Fin 13) (hk : k ≠ slot) (ha : k ≠ address) (hv : k ≠ value) :
      z.regs k = x.regs k :=
    (hz_reg k ha hv).trans (Data.set_regs_of_ne hk _)
  have hs := save_exec w L z i b ((hkeep _ (by decide) (by decide) (by decide)).trans h.one_eq)
    ((hkeep _ (by decide) (by decide) (by decide)).trans h.target_eq)
    ((hkeep _ (by decide) (by decide) (by decide)).trans hi) (Data.set_regs_self ..)
    (by fits) (by fits)
  have hm : z.mem = x.mem := by
    unfold z gotField
    split_ifs <;> rfl
  refine ⟨advanced z L i b, ha.within.seq (hz.seq hs.within), ?_, Data.set_regs_self ..,
    by wram_simp [advanced, (hz_reg slot (by decide) (by decide)).trans (Data.set_regs_self ..), j],
    by wram_simp [advanced],
    by wram_simp [advanced, z, gotField, a, j],
    by wram_simp [advanced, hm, b, j]⟩
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  constructor <;> wram_simp [advanced] <;> rw [hkeep _ (by decide) (by decide) (by decide)] <;>
    assumption

private theorem field_congr (L : Layout) (m m' : ℕ → ℕ)
    (h : ∀ p < L.source + L.prefixLen, m' p = m p) (j : ℕ) :
    L.field m' j = L.field m j := by
  unfold Layout.field
  split
  · rw [h _ (by omega)]
  · rfl

private theorem field_fits (w : ℕ) (L : Layout) (m : ℕ → ℕ) (h2 : Fits w 2)
    (hsrc : ∀ j < L.prefixLen, Fits w (m (L.source + j))) (j : ℕ) :
    Fits w (L.field m j) := by
  unfold Layout.field
  split_ifs <;> first | exact hsrc j ‹_› | exact fits_zero w | fits

private theorem regs_fit_of_config (w : ℕ) (L : Layout) (x : Data 13)
    (h : Config L x) (h2 : Fits w 2) (hwidth : Fits w L.width)
    (hdata : Fits w (L.prefixLen + 2 * L.data)) (hsep : L.source + L.prefixLen ≤ L.target)
    (hfit : Fits w (L.target + L.cells))
    (hi : Fits w (x.regs index)) (hs : Fits w (x.regs slot))
    (ha : Fits w (x.regs address)) (hv : Fits w (x.regs value)) :
    ∀ r, Fits w (x.regs r) := by
  intro r
  match r with
  | 0 | 10 | 11 | 12 => assumption
  | 9 => exact h.zero_eq.symm ▸ fits_zero w
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    wram_simp [h.stop_eq, h.width_eq, h.source_eq, h.pre_eq, h.end_eq, h.target_eq,
      h.one_eq, h.two_eq]
    first | exact hwidth | exact hdata | exact h2 | fits

/-- Initialize every processor slot in row-major order from the exact frame prefix and preserve
the source and all surrounding memory. The clock is linear in the rectangle's bit capacity, and
all registers, source prefix cells, and written rectangle cells remain `w`-bit words. -/
theorem code_exec (w : ℕ) (L : Layout) (m : ℕ → ℕ) (hw : 0 < L.width) (h2 : Fits w 2)
    (hwidth : Fits w L.width) (hdata : Fits w (L.prefixLen + 2 * L.data))
    (hsep : L.source + L.prefixLen ≤ L.target) (hfit : Fits w (L.target + L.cells))
    (hsrc : ∀ j < L.prefixLen, Fits w (m (L.source + j))) :
    ∃ y, ExecWithin w code (initial L m) y (13 * L.cells + 2) ∧
      (∀ p < L.cells, y.mem (L.target + p) = L.field m (p % L.width)) ∧
      (∀ a, a < L.target ∨ L.target + L.cells ≤ a → y.mem a = m a) ∧
      (∀ r, Fits w (y.regs r)) ∧
      (∀ j < L.prefixLen, Fits w (y.mem (L.source + j))) ∧
      ∀ p < L.cells, Fits w (y.mem (L.target + p)) := by
  let P (i : ℕ) (x : Data 13) := Config L x ∧
    (∀ p < i, x.mem (L.target + p) = L.field m (p % L.width)) ∧
    (∀ a, a < L.target ∨ L.target + i ≤ a → x.mem a = m a) ∧
    (∀ r, Fits w (x.regs r))
  have hstep (x : Data 13) (hx : P (x.regs index) x) (hi : x.regs index < L.cells) :
      ∃ y, ExecWithin w body x y 11 ∧ P (x.regs index + 1) y ∧
        y.regs index = x.regs index + 1 := by
    let i := x.regs index
    obtain ⟨y, hcode, hy, hidx, hslot, haddr, hval, hm⟩ := body_exec w L x i hx.1 rfl hw h2
      (by fits) (by fits)
    have hfield : L.field x.mem (i % L.width) = L.field m (i % L.width) :=
      field_congr L m x.mem (fun a ha => hx.2.2.1 a (.inl (ha.trans_le hsep))) _
    refine ⟨y, hcode, ⟨hy, ?_, ?_, regs_fit_of_config w L y hy h2 hwidth hdata hsep hfit
      (hidx.symm ▸ by fits) (hslot.symm ▸ hwidth.of_le (Nat.le_of_lt (Nat.mod_lt i hw)))
      (haddr.symm ▸ by fits) ((hval.trans hfield).symm ▸ field_fits w L m h2 hsrc _)⟩, hidx⟩
    · intro p hp
      rw [hm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
      · update_simp
        exact hx.2.1 p hp
      · rw [Function.update_self, hfield]
    · intro a ha
      rw [hm, Function.update_of_ne (by rcases ha with h | h <;> omega)]
      exact hx.2.2.1 a (ha.imp id (by omega))
  obtain ⟨y, hy, h, _⟩ := ExecWithin.loop_count (index := index) (limit := stop)
    (N := L.cells) P (fun _ h => h.1.stop_eq) hstep (Nat.zero_le _)
    ⟨initial_config L m, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl,
      regs_fit_of_config w L (initial L m) (initial_config L m) h2 hwidth hdata hsep hfit
        (fits_zero w) (fits_zero w) (fits_zero w) (fits_zero w)⟩
  exact ⟨y, hy.mono (show (L.cells - 0) * (11 + 2) + 2 ≤ 13 * L.cells + 2 by omega),
    h.2.1, h.2.2.1, h.2.2.2,
    fun j hj => h.2.2.1 (L.source + j) (.inl (by omega)) ▸ hsrc j hj,
    fun p hp => h.2.1 p hp ▸ field_fits w L m h2 hsrc _⟩

/-- Every processor and bit slot is written at its literal flat address, with all registers,
source prefix cells, and written slots fitting in `w` bits. -/
theorem code_rows (w : ℕ) (L : Layout) (m : ℕ → ℕ) (hw : 0 < L.width) (h2 : Fits w 2)
    (hwidth : Fits w L.width) (hdata : Fits w (L.prefixLen + 2 * L.data))
    (hsep : L.source + L.prefixLen ≤ L.target) (hfit : Fits w (L.target + L.cells))
    (hsrc : ∀ j < L.prefixLen, Fits w (m (L.source + j))) :
    ∃ y, ExecWithin w code (initial L m) y (13 * L.cells + 2) ∧
      (∀ (p : Fin L.count) (j : Fin L.width),
        y.mem (L.target + p.val * L.width + j.val) = L.field m j.val) ∧
      (∀ a, a < L.target ∨ L.target + L.cells ≤ a → y.mem a = m a) ∧
      (∀ r, Fits w (y.regs r)) ∧
      (∀ j < L.prefixLen, Fits w (y.mem (L.source + j))) ∧
      ∀ (p : Fin L.count) (j : Fin L.width),
        Fits w (y.mem (L.target + p.val * L.width + j.val)) := by
  obtain ⟨y, hy, hslots, hframe, hregs, hsrcFits, hdstFits⟩ :=
    code_exec w L m hw h2 hwidth hdata hsep hfit hsrc
  have hcell (p : Fin L.count) (j : Fin L.width) : p.val * L.width + j.val < L.cells := by
    have hp := p.isLt
    have hj := j.isLt
    unfold Layout.cells
    stride_omega
  refine ⟨y, hy, ?_, hframe, hregs, hsrcFits, ?_⟩
  · intro p j
    have hm : (p.val * L.width + j.val) % L.width = j.val := by
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
    rw [Nat.add_assoc, hslots _ (hcell p j), hm]
  · intro p j
    rw [Nat.add_assoc]
    exact hdstFits _ (hcell p j)

private example :
    let L : Layout := ⟨0, 1, 2, 3, 1, 1⟩
    let m (a : ℕ) := if a = 0 then 1 else 0
    ∃ y, ExecWithin 4 code (initial L m) y 41 ∧
      (∀ r, Fits 4 (y.regs r)) ∧ (∀ j < 1, Fits 4 (y.mem (0 + j))) ∧
      ∀ p < 3, Fits 4 (y.mem (2 + p)) := by
  let L : Layout := ⟨0, 1, 2, 3, 1, 1⟩
  obtain ⟨y, he, _, _, hr, hs, hd⟩ := code_exec 4 L
    (fun a => if a = 0 then 1 else 0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) fun j hj => by
      dsimp [L] at hj
      obtain rfl : j = 0 := by omega
      decide
  exact ⟨y, he, hr, hs, hd⟩

end Cslib.WordRAM.RegisterTrace.Jobs.PinBaseline

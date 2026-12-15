/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementScan
public import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native arithmetic for a physical placement owner

The same program handles both layouts. It tests the selected color bit, extracts
the packed tag and surviving lane, and applies the two displacements on a thin
arc before packing the destination. Its instruction bound is independent of all
graph parameters.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOwner

open WordRAM ShrinkVertexStep

private abbrev baseReg : Fin 18 := 0
private abbrev laneReg : Fin 18 := 1
private abbrev colorReg : Fin 18 := 2
private abbrev offsetReg : Fin 18 := 3
private abbrev destReg : Fin 18 := 4
private abbrev shiftReg : Fin 18 := 5
private abbrev firstReg : Fin 18 := 6
private abbrev lowReg : Fin 18 := 7
private abbrev highReg : Fin 18 := 8
private abbrev tagsReg : Fin 18 := 9
private abbrev lanesReg : Fin 18 := 10
private abbrev twoReg : Fin 18 := 11
private abbrev zeroReg : Fin 18 := 12
private abbrev bitReg : Fin 18 := 13
private abbrev tagReg : Fin 18 := 14
private abbrev suffixReg : Fin 18 := 15
private abbrev scratch : Fin 18 := 16

/-- Output register containing the packed owner number. -/
abbrev result : Fin 18 := 17

/-- Fixed arithmetic block for the old base, its color and offset, and the outgoing arc. -/
def code : Code .exact 18 :=
  ram_exact[bitReg ← laneReg >>> colorReg; bitReg ← bitReg % twoReg;
    tagReg ← laneReg >>> lowReg; tagReg ← tagReg % tagsReg;
    suffixReg ← laneReg >>> highReg; suffixReg ← suffixReg % lanesReg;
    if bitReg = zeroReg then [tagReg ← tagReg ^^^ offsetReg;
      if firstReg = zeroReg then [baseReg ← destReg;
        scratch ← shiftReg >>> lowReg; scratch ← scratch % tagsReg;
        tagReg ← tagReg ^^^ scratch; scratch ← shiftReg >>> highReg;
        scratch ← scratch % lanesReg; suffixReg ← suffixReg ^^^ scratch]
      else [baseReg ← baseReg]] else [baseReg ← baseReg];
    result ← tagsReg * baseReg; result ← tagReg + result;
    result ← lanesReg * result; result ← suffixReg + result]

private theorem pack_lt {n k r x t g : ℕ} (hx : x < n) (ht : t < 2 ^ k) (hg : g < 2 ^ r) :
    g + 2 ^ r * (t + 2 ^ k * x) < n * 2 ^ k * 2 ^ r := by
  rw [Nat.add_comm t, Nat.add_comm g]
  exact Nat.mul_add_lt_mul_of_lt_of_lt (Nat.mul_add_lt_mul_of_lt_of_lt hx ht) hg

/-- The thirteen argument registers hold the physical row and its level dimensions. -/
structure Ready (j r : ℕ) (first : Bool) (x lane color offset dest shift : ℕ)
    (a : Data 18) : Prop where
  base : a.regs 0 = x
  laneWord : a.regs 1 = lane
  colorWord : a.regs 2 = color
  offsetWord : a.regs 3 = offset
  target : a.regs 4 = dest
  displacement : a.regs 5 = shift
  layout : a.regs 6 = first.toNat
  tagStart : a.regs 7 = 2 * 2 ^ j + 1 + j
  laneStart : a.regs 8 = 2 * 2 ^ j + 1 + j + tagBits (2 ^ j)
  tagCount : a.regs 9 = 2 ^ tagBits (2 ^ j)
  laneCount : a.regs 10 = 2 ^ r
  two : a.regs 11 = 2
  zero : a.regs 12 = 0

/-- The scalar arithmetic uses at most 22 native ticks, leaving all memory unchanged. -/
theorem exec_from {w n j r x lane color offset dest shift : ℕ} (first : Bool) (a : Data 18)
    (ready : Ready j r first x lane color offset dest shift a)
    (hx : x < n) (hd : dest < n) (ho : offset < 2 ^ tagBits (2 ^ j))
    (hlane : Fits w lane) (hshift : Fits w shift)
    (room : Fits w (n * 2 ^ tagBits (2 ^ j) * 2 ^ r)) :
    ∃ y, ExecWithin w code a y 22 ∧
      y.mem = a.mem ∧ y.regs result = ownerWord j r first x lane color offset dest shift := by
  let k := tagBits (2 ^ j)
  let low := 2 * 2 ^ j + 1 + j
  have win (a b c : ℕ) : (a >>> b) % 2 ^ c < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos _)
  have tag := win lane low k
  have suffix := win lane (low + k) r
  have tilted := Nat.xor_lt_two_pow tag ho
  have remote := Nat.xor_lt_two_pow tilted (win shift low k)
  have moved := Nat.xor_lt_two_pow suffix (win shift (low + k) r)
  have pack {z t g : ℕ} (hz : z < n) (ht : t < 2 ^ k) (hg : g < 2 ^ r) :
      Fits w (g + 2 ^ r * (t + 2 ^ k * z)) := lt_trans (pack_lt hz ht hg) room
  have plain := pack hx tag suffix
  have localFit := pack hx tilted suffix
  have remoteFit := pack hd remote moved
  have tagFits : Fits w (2 ^ k - 1) := by
    have full := pack (z := 0) (t := 2 ^ k - 1) (g := 0) (by omega)
      (by have := Nat.two_pow_pos k; omega) (Nat.two_pow_pos _)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at full
    exact full.of_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r))
  have laneFits : Fits w (2 ^ r - 1) := by
    simpa using pack (z := 0) (t := 0) (g := 2 ^ r - 1) (by omega) (Nat.two_pow_pos _)
      (by have := Nat.two_pow_pos r; omega)
  have shrLane (b : ℕ) : Fits w (lane >>> b) := hlane.of_le (Nat.shiftRight_le ..)
  have shrShift (b : ℕ) : Fits w (shift >>> b) := hshift.of_le (Nat.shiftRight_le ..)
  have middle (z t : ℕ) (bound : Fits w (2 ^ r * (t + 2 ^ k * z))) :
      Fits w (t + 2 ^ k * z) := bound.of_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos r))
  have hmask := Nat.mod_le (lane >>> color) 2
  have hbit := (shrLane color).of_le hmask
  have p0 := plain.of_le (Nat.le_add_left _ _)
  have p1 := localFit.of_le (Nat.le_add_left _ _)
  have p2 := remoteFit.of_le (Nat.le_add_left _ _)
  have m0 := middle _ _ p0
  have m1 := middle _ _ p1
  have m2 := middle _ _ p2
  have b0 := m0.of_le (Nat.le_add_left _ _)
  have b2 := m2.of_le (Nat.le_add_left _ _)
  have bit : (lane >>> color) % 2 = (lane.testBit color).toNat := by
    rw [Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  rw [bit] at hbit
  cases first <;> cases h : lane.testBit color <;> rw [h] at hbit <;>
    wram_exec [code, baseReg, laneReg, colorReg, offsetReg, destReg, shiftReg, firstReg,
      lowReg, highReg, tagsReg, lanesReg, twoReg, zeroReg, ready.base, ready.laneWord,
      ready.colorWord, ready.offsetWord, ready.target, ready.displacement, ready.layout,
      ready.tagStart, ready.laneStart, ready.tagCount, ready.laneCount, ready.two, ready.zero,
      bit, h, shrLane, shrShift, hbit, plain, localFit, remoteFit, p0, p1, p2, m0, m1, m2, b0,
      b2] <;>
    exact ⟨rfl, by simp [ownerWord, window, ← Nat.shiftRight_eq_div_pow, h]⟩

private def fetch : Code .exact 18 :=
  ram_exact[scratch ← baseReg / laneReg; laneReg ← baseReg % laneReg; baseReg ← scratch;
    colorReg ← colorReg + baseReg; colorReg ← *colorReg;
    offsetReg ← offsetReg + baseReg; offsetReg ← *offsetReg;
    suffixReg ← laneReg >>> tagReg; suffixReg ← suffixReg % bitReg;
    scratch ← baseReg * bitReg; scratch ← scratch + suffixReg;
    destReg ← destReg + scratch; destReg ← *destReg;
    shiftReg ← shiftReg + scratch; shiftReg ← *shiftReg]

/-- One indexed owner query, including the four physical memory reads. -/
def lookup : Code .exact 18 := .seq fetch code

/-- The level constants, array addresses and single source index supplied to the query. -/
def queryInitial (T : Tables) (j r : ℕ) (first : Bool) (i : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  let low := 2 * 2 ^ j + 1 + j
  let k := tagBits (2 ^ j)
  let fixed : Fin 18 → ℕ := ![0, 2 ^ shrinkBits j r, T.colors, T.offsets, T.targets, T.shifts, 0,
    low, low + k, 2 ^ k, 2 ^ r, 2, 0, 2 ^ j, 2 * 2 ^ j + 1, 0, 0, 0]
  ⟨Function.update (Function.update fixed 0 i) 6 first.toNat, mem⟩

/-- The caller may reuse any previous scratch contents. -/
def QueryReady (T : Tables) (j r : ℕ) (first : Bool) (i : ℕ) (a : Data 18) : Prop :=
  ∀ h : Fin 18, h.val < 15 → a.regs h = (queryInitial T j r first i a.mem).regs h

/-- Reuse the graph and level registers while replacing the layout and source vertex. -/
theorem QueryReady.retarget {T : Tables} {j r old new : ℕ} {first next : Bool} {x y : Data 18}
    (ready : QueryReady T j r first old x) (atVertex : y.regs 0 = new)
    (atLayout : y.regs 6 = next.toNat)
    (keep : ∀ h : Fin 18, h.val < 15 → h ≠ 0 → h ≠ 6 → y.regs h = x.regs h) :
    QueryReady T j r next new y := by
  intro h low
  by_cases is0 : h = 0
  · subst h; exact atVertex
  by_cases is6 : h = 6
  · subst h; exact atLayout
  apply (keep h low is0 is6).trans ((ready h low).trans ?_)
  simp only [queryInitial, Function.update_of_ne is6, Function.update_of_ne is0]

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}

private theorem fetch_exec {w limit : ℕ} (T : Tables) (first : Bool) (a : Data 18)
    (u : Fin (n * 2 ^ shrinkBits j r)) (ready : QueryReady T j r first u.val a)
    (alloc : T.Allocated n (2 ^ j) limit) (hlimit : Fits w limit)
    (hu : Fits w u.val) :
    let x := u.val / 2 ^ shrinkBits j r
    let lane := u.val % 2 ^ shrinkBits j r
    let arc := x * 2 ^ j + slotKey j lane
    ∃ y, ExecWithin w fetch a y 15 ∧ y.mem = a.mem ∧
      Ready j r first x lane (a.mem (T.colors + x)) (a.mem (T.offsets + x))
        (a.mem (T.targets + arc)) (a.mem (T.shifts + arc)) y := by
  intro x lane arc
  have hspan := Nat.two_pow_pos (shrinkBits j r)
  have hx : x < n := (Nat.div_lt_iff_lt_mul hspan).mpr u.isLt
  let mask := 2 * 2 ^ j + 1
  have hs : slotKey j lane = (lane >>> mask) % 2 ^ j := by
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  have hi : slotKey j lane < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have ha : arc < n * 2 ^ j := by
    simpa only [arc, Nat.mul_comm (2 ^ j)] using Nat.mul_add_lt_mul_of_lt_of_lt hx hi
  have xf := hu.of_le (Nat.div_le_self u.val (2 ^ shrinkBits j r))
  have lf := hu.of_le (Nat.mod_le u.val (2 ^ shrinkBits j r))
  have clipped : Fits w (lane >>> mask) := lf.of_le (Nat.shiftRight_le ..)
  have sf : Fits w ((lane >>> mask) % 2 ^ j) := clipped.of_le (Nat.mod_le ..)
  have cf := hlimit.of_le (Nat.le_trans (Nat.add_le_add_left hx.le _) alloc.colors)
  have ofit := hlimit.of_le (Nat.le_trans (Nat.add_le_add_left hx.le _) alloc.offsets)
  have tf := hlimit.of_le (Nat.le_trans (Nat.add_le_add_left ha.le _) alloc.targets)
  have df := hlimit.of_le (Nat.le_trans (Nat.add_le_add_left ha.le _) alloc.shifts)
  have af := tf.of_le (show arc ≤ T.targets + arc by omega)
  have mf := af.of_le (show x * 2 ^ j ≤ arc by dsimp only [arc]; omega)
  have ri : a.regs baseReg = u.val := ready baseReg (by decide)
  have rs : a.regs laneReg = 2 ^ shrinkBits j r := ready laneReg (by decide)
  have rc : a.regs colorReg = T.colors := ready colorReg (by decide)
  have ro : a.regs offsetReg = T.offsets := ready offsetReg (by decide)
  have rd : a.regs destReg = T.targets := ready destReg (by decide)
  have rh : a.regs shiftReg = T.shifts := ready shiftReg (by decide)
  have rn : a.regs bitReg = 2 ^ j := ready bitReg (by decide)
  have rm : a.regs tagReg = mask := ready tagReg (by decide)
  have hdeg := Nat.two_pow_pos j
  change Fits w x at xf
  change Fits w lane at lf
  dsimp only [arc] at af tf df
  rw [hs] at af tf df
  have run : ∃ y, ExecWithin w fetch a y 15 ∧ y.mem = a.mem ∧
      y.regs baseReg = x ∧ y.regs laneReg = lane ∧
      y.regs colorReg = a.mem (T.colors + x) ∧ y.regs offsetReg = a.mem (T.offsets + x) ∧
      y.regs destReg = a.mem (T.targets + arc) ∧ y.regs shiftReg = a.mem (T.shifts + arc) := by
    wram_exec [fetch, ri, rs, rc, ro, rd, rh, rn, rm, xf, lf, clipped, cf, ofit, tf, df, af, mf, sf]
    refine ⟨rfl, ?_⟩
    wram_simp [arc, hs, x, lane, rs, ri, rc, ro, rd, rh, rn, rm]
  obtain ⟨y, hy, hm, rbase, rlane, rcolor, roffset, rdest, rshift⟩ := run
  refine ⟨y, hy, hm, rbase, rlane, rcolor, roffset, rdest, rshift, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact (hy.regs_eq (by decide)).trans (ready _ (by decide))

/-- The lookup returns the exact physical destination of the given source index in
at most 37 native ticks, independently of the layout, degree and level size. -/
theorem lookup_layout_exec {w limit : ℕ} (T : Tables) (step : ShrinkVertexStep A B)
    (useSource : Bool) (a : Data 18)
    (u : Fin (n * 2 ^ shrinkBits j r)) (ready : QueryReady T j r useSource u.val a)
    (alloc : T.Allocated n (2 ^ j) limit) (tables : T.Holds step a.mem) (hlimit : Fits w limit)
    (src : Fits w (n * 2 ^ shrinkBits j r))
    (dst : Fits w (n * 2 ^ tagBits (2 ^ j) * 2 ^ r)) :
    ∃ y, ExecWithin w lookup a y 37 ∧ y.mem = a.mem ∧
      y.regs result = (step.layoutOwner useSource u).val := by
  obtain ⟨⟨x, b⟩, rfl⟩ := (positionNumber _ _).surjective u
  let u := positionNumber _ _ (x, b)
  let lane := (BitString.equivFin _ b).val
  let slot : Fin (2 ^ j) := ⟨slotKey j lane, Nat.mod_lt _ (Nat.two_pow_pos j)⟩
  have hx : u.val / 2 ^ shrinkBits j r = x.val :=
    congrArg Fin.val (congrArg Prod.fst ((positionNumber _ _).symm_apply_apply (x, b)))
  have hb : u.val % 2 ^ shrinkBits j r = lane := by
    have e := congrArg Prod.snd ((positionNumber _ _).symm_apply_apply (x, b))
    exact congrArg Fin.val ((BitString.equivFin _).symm_apply_eq.mp e)
  obtain ⟨v, hfetch, hm, hr⟩ :=
    fetch_exec T useSource a u ready alloc hlimit (src.of_le u.isLt.le)
  rw [hx, hb, tables.color, tables.offset, tables.target x slot, tables.shift x slot] at hr
  have span : Fits w (2 ^ shrinkBits j r) :=
    src.of_le (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt x.isLt))
  obtain ⟨y, hy, hym, hv⟩ := exec_from useSource v hr x.isLt (A.base (x, slot)).1.isLt
    (tagNumbers _ (step.geometry.offset x)).isLt
    (span.of_le (BitString.equivFin _ b).isLt.le)
    (span.of_le (BitString.equivFin _ (A.shift (x, slot))).isLt.le) dst
  exact ⟨y, hfetch.seq hy, hym.trans hm, hv.trans (step.layoutOwner_eq_word useSource x b).symm⟩

/-- The lookup returns the exact physical destination of the given source index in
at most 37 native ticks, independently of the layout, degree and level size. -/
theorem lookup_exec {w limit : ℕ} (T : Tables) (step : ShrinkVertexStep A B) (a : Data 18)
    (u : Fin (n * 2 ^ shrinkBits j r)) (ready : QueryReady T j r step.layout u.val a)
    (alloc : T.Allocated n (2 ^ j) limit) (tables : T.Holds step a.mem) (hlimit : Fits w limit)
    (src : Fits w (n * 2 ^ shrinkBits j r))
    (dst : Fits w (n * 2 ^ tagBits (2 ^ j) * 2 ^ r)) :
    ∃ y, ExecWithin w lookup a y 37 ∧ y.mem = a.mem ∧ y.regs result = (step.ownerKey u).val :=
  lookup_layout_exec T step step.layout a u ready alloc tables hlimit src dst

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeOwner

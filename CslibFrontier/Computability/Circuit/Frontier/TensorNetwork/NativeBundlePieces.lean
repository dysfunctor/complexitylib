/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBundleWidths
public import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBundleWidths
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Writing the complete balanced-piece descriptor of a bundle

The heavy-width pass runs once. In motif order, write four contiguous words
per pair: the starting AB bit, its length, the original CD arc, and its length.
Zero-width pieces receive their ordinary four-word records.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieces

open WordRAM ShrinkVertexStep NativeWidths

private abbrev index : Fin 16 := 3
private abbrev limit : Fin 16 := 4
private abbrev one : Fin 16 := 9
private abbrev heavy : Fin 16 := 2
private abbrev dest : Fin 16 := 15

private def start : Code .exact 16 := ram_exact[index ← #0; limit ← #3; limit ← limit * heavy]
private def store : Code .exact 16 :=
  ram_exact[*dest ← offset; dest ← dest + one; *dest ← abWidth; dest ← dest + one;
    *dest ← ordinal; dest ← dest + one; *dest ← cdWidth; dest ← dest + one; index ← index + one]
private def emit : Code .exact 16 := .seq piece store

/-- Sum the actual thick wires, then write one descriptor for each paired CD motif. -/
def code : Code .exact 16 := .seq sumCode (.seq start (.loop (.lt index limit) emit))

/-- Numeric contents of a single paired descriptor in physical order. -/
def row (mem : ℕ → ℕ) (list wb q : ℕ) (i : Fin (3 * q)) : Fin 4 → ℕ :=
  let total := heavyWidth mem wb list q
  ![pieceStart total (3 * q) i.val, Fin.balancedBlockSize total (3 * q) i,
    mem (list + (q + i.val)), widthAt mem wb list (q + i.val)]

private structure Layout (list wb q total : ℕ) (x : Data 16) : Prop where
  listAt : x.regs 0 = list
  widthAt : x.regs 1 = wb
  heavyAt : x.regs 2 = q
  lenAt : x.regs limit = 3 * q
  sumAt : x.regs mass = total
  oneAt : x.regs one = 1

private theorem emit_exec {w list wb q dst arcs : ℕ} (mem : ℕ → ℕ) (x : Data 16)
    (i : Fin (3 * q)) (cfg : Layout list wb q (heavyWidth mem wb list q) x)
    (idx : x.regs index = i.val) (addr : x.regs dest = dst + 4 * i.val)
    (frame : ∀ z < dst, x.mem z = mem z) (raw : mem (list + (q + i.val)) < arcs)
    (oldList : list + 4 * q ≤ dst) (oldWidths : wb + arcs ≤ dst)
    (space : Fits w (dst + 4 * (3 * q))) (three : Fits w 3)
    (totalFit : Fits w (heavyWidth mem wb list q)) :
    ∃ y, ExecWithin w emit x y 23 ∧ Layout list wb q (heavyWidth mem wb list q) y ∧
      y.regs index = i.val + 1 ∧ y.regs dest = dst + 4 * (i.val + 1) ∧
      y.mem = writeWords x.mem (dst + 4 * i.val) (row mem list wb q i) := by
  have hi := i.isLt
  have key : x.mem (list + (q + i.val)) = mem (list + (q + i.val)) := frame _ (by omega)
  have wid : widthAt x.mem wb list (q + i.val) = widthAt mem wb list (q + i.val) := by
    unfold widthAt
    rw [key, frame _ (by omega)]
  obtain ⟨z, query, zm, pos, len, arc, cd⟩ := piece_exec i x cfg.listAt cfg.widthAt cfg.heavyAt
    idx cfg.sumAt cfg.oneAt (key ▸ raw) three
    (space.of_le (by omega)) (space.of_le (by omega)) totalFit
  have keep (h : Fin 16) (low : h.val < 6 ∨ h = one ∨ h = dest := by decide) :
      z.regs h = x.regs h :=
    query.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun r => r.val < 6 ∨ r = one ∨ r = dest) (by decide) h low)
  let a := dst + 4 * i.val
  let words := row mem list wb q i
  have w₀ : z.regs offset = words 0 := pos
  have w₁ : z.regs abWidth = words 1 := len
  have w₂ : z.regs ordinal = words 2 := arc.trans key
  have w₃ : z.regs cdWidth = words 3 := cd.trans wid
  have oneZ := (keep one).trans cfg.oneAt
  have destZ : z.regs dest = a := (keep dest).trans addr
  have ix := (keep index).trans idx
  have room (k : ℕ) (le : k ≤ 4) : Fits w (a + k) := space.of_le (by dsimp [a]; omega)
  have next := space.of_le (show i.val + 1 ≤ _ by omega)
  have save : ∃ y, ExecWithin w store z y 9 ∧ Layout list wb q (heavyWidth mem wb list q) y ∧
      y.regs index = i.val + 1 ∧ y.regs dest = a + 4 ∧
      y.mem = writeWords x.mem a words := by
    wram_exec [store, destZ, oneZ, ix, w₀, w₁, w₂, w₃, room 1 (by decide),
      room 2 (by decide), room 3 (by decide), room 4 (by decide), next]
    refine ⟨⟨(keep 0).trans cfg.listAt, (keep 1).trans cfg.widthAt, (keep 2).trans cfg.heavyAt,
      (keep limit).trans cfg.lenAt, (keep mass).trans cfg.sumAt, oneZ⟩, rfl, rfl, ?_⟩
    change Function.update (Function.update (Function.update (Function.update z.mem a (words 0))
      (a + 1) (words 1)) (a + 2) (words 2)) (a + 3) (words 3) = _
    rw [zm]
    rfl
  obtain ⟨y, run, state, idx', ptr, written⟩ := save
  exact ⟨y, query.seq run, state, idx', ptr.trans (by dsimp [a]; omega), written⟩

/-- Every descriptor is materialized exactly once. The heavy scan costs eight ticks per
wire and the output pass costs 25 per motif, with ten ticks of setup and loop exits. -/
theorem exec {w list wb q dst arcs : ℕ} (x : Data 16)
    (ls : x.regs 0 = list) (ws : x.regs 1 = wb) (nr : x.regs 2 = q) (out : x.regs 15 = dst)
    (arcsAt : ∀ k < 4 * q, x.mem (list + k) < arcs)
    (oldList : list + 4 * q ≤ dst) (oldWidths : wb + arcs ≤ dst)
    (space : Fits w (dst + 4 * (3 * q))) (three : Fits w 3)
    (totalFit : Fits w (heavyWidth x.mem wb list q)) :
    ∃ y, ExecWithin w code x y (8 * q + 25 * (3 * q) + 10) ∧
      (∀ (i : Fin (3 * q)) (c : Fin 4), y.mem (dst + 4 * i.val + c.val) = row x.mem list wb q i c) ∧
      ∀ z, z < dst ∨ dst + 4 * (3 * q) ≤ z → y.mem z = x.mem z := by
  obtain ⟨z, sumRun, mem, oneZ, totalZ⟩ := sum_exec x ls ws nr
    (fun k hk => arcsAt k (by omega)) (space.of_le (by omega)) (space.of_le (by omega)) totalFit
    (three.of_le (by decide))
  have old (h : Fin 16) (hi : h.val < 4 ∨ h = dest := by decide) :=
    sumRun.regs_eq (Code.preserves_of_preservesAllPred (P := fun r => r.val < 4 ∨ r = dest)
      (by decide) h hi)
  let total := heavyWidth x.mem wb list q
  let inv (v : Data 16) := Layout list wb q total v ∧ v.regs dest = dst + 4 * v.regs index
  have nrZ := (old heavy).trans nr
  have size := space.of_le (show 3 * q ≤ _ by omega)
  have first : ∃ a, ExecWithin w start z a 3 ∧ inv a ∧ a.regs index = 0 ∧ a.mem = x.mem := by
    wram_exec [start, nrZ, three, size]
    exact ⟨⟨⟨(old 0).trans ls, (old 1).trans ws, nrZ, rfl, totalZ, oneZ⟩,
      (old dest).trans out⟩, rfl, mem⟩
  obtain ⟨a, beginRun, ready, zero, input⟩ := first
  obtain ⟨y, run, saved, frame⟩ := ExecWithin.loop_writeWords (ticks := 23) emit index limit
    a dst x.mem (row x.mem list wb q) inv ready zero input (fun _ ok => ok.1.lenAt) (by
      intro v valid frame more
      let i : Fin (3 * q) := ⟨v.regs index, more⟩
      obtain ⟨y, run, cfg', idx, ptr', wm⟩ := emit_exec x.mem v i valid.1 rfl valid.2
        (fun k hk => frame k (.inl hk)) (arcsAt _ (by have := i.isLt; omega))
        oldList oldWidths space three totalFit
      exact ⟨y, run, ⟨cfg', idx ▸ ptr'⟩, idx, wm⟩)
  exact ⟨y, (sumRun.seq (beginRun.seq run)).mono (by omega), saved, frame⟩

/-- The four stored words describe the actual paired motif. A uniform bound on old wire
widths suffices for all heavy-width arithmetic in this bundle. -/
theorem physical_exec {K : Type} {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (N : A.Network K)
    {w table wb dst W : ℕ} (b : Geometry.Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
      (BitString r) (2 ^ j)) (x : Data 16) :
    let q := Geometry.quarter (2 ^ j)
    let start := table + (bundleNumber n j r b).val * bundleStride j
    let O := relativeBundleOrder step.geometry
    let demand (h : Fin (3 * q)) := O.demandAt (step.inputNetwork N).width (O.motifOrder (b, h))
    x.regs 0 = start → x.regs 1 = wb → x.regs 2 = q → x.regs 15 = dst →
    (∀ a : Fin (bundleStride j),
      x.mem (table + ((bundleNumber n j r b).val * bundleStride j + a.val)) =
        (step.orderedAt (bundleNumber n j r b) a).val.val) →
    (∀ u : Fin (arcCount n j r), x.mem (wb + u.val) = N.width ((arcNumber n _ _).symm u)) →
    (∀ e, N.width e ≤ W) → start + 4 * q ≤ dst → wb + arcCount n j r ≤ dst →
    Fits w (dst + 4 * (3 * q)) → Fits w 3 → Fits w (q * W) →
    ∃ y, ExecWithin w code x y (8 * q + 25 * (3 * q) + 10) ∧
      (∀ i : Fin (3 * q), let a := dst + 4 * i.val
        y.mem a = ∑ t : Fin i.val, demand ⟨t.val, t.isLt.trans i.isLt⟩ .ab ∧
        y.mem (a + 1) = demand i .ab ∧ y.mem (a + 2) = x.mem (start + (q + i.val)) ∧
        y.mem (a + 3) = demand i .cd) ∧
      ∀ z, z < dst ∨ dst + 4 * (3 * q) ≤ z → y.mem z = x.mem z := by
  intro q start O demand ls ws nr destAt stored inputs bounded oldList oldWidths space three fit
  have raw (k : ℕ) (hk : k < 4 * q) : x.mem (start + k) < arcCount n j r := by
    let a : Fin (bundleStride j) := ⟨k, hk⟩
    rw [show start + k = table + ((bundleNumber n j r b).val * bundleStride j + a.val) by
      dsimp only [start, a]; omega, stored a]
    exact Fin.isLt _
  have widthBound (i : Fin q) : widthAt x.mem wb start i.val ≤ W := by
    let u : Fin (arcCount n j r) := ⟨_, raw i.val (by have := i.isLt; omega)⟩
    exact (inputs u).trans_le (bounded _)
  have total : heavyWidth x.mem wb start q ≤ q * W := calc
    _ ≤ ∑ _ : Fin q, W := Finset.sum_le_sum fun i _ => widthBound i
    _ = _ := by simp
  obtain ⟨y, run, rows, frame⟩ := exec x ls ws nr destAt raw oldList oldWidths
    space three (fit.of_le total)
  have physical := step.demandWidths_read N b x.mem table wb stored inputs
  refine ⟨y, run, fun i => ?_, frame⟩
  refine ⟨(rows i 0).trans ((pieceStart_eq_sum _ _ i).trans ?_),
    (rows i 1).trans (physical i).1.symm, rows i 2, (rows i 3).trans (physical i).2.symm⟩
  exact Finset.sum_congr rfl (fun t _ => (physical ⟨t.val, t.isLt.trans i.isLt⟩).1.symm)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieces

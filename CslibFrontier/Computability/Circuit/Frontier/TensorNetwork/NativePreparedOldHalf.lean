/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRecordOrder
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Read the actual old half-wire of a prepared record

The local ordinal gives a sorted old owner and an oriented slot. Read the
numbered old owner from the placement tape, follow the inverse route only
for an arrival, and load the width of the resulting departure dart.
The original half-wire ordinal keeps its own orientation for the hidden bits.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedOldHalf

open WordRAM Geometry SixPartyLayout BitString

/-- Bases of the sorted owner pairs and the numbered old width and inverse route tapes. -/
structure Arrays where
  owners : ℕ
  widths : ℕ
  inverse : ℕ

private abbrev owners : Fin 19 := 0
private abbrev widths : Fin 19 := 1
private abbrev inverse : Fin 19 := 2
private abbrev vertex : Fin 19 := 3
private abbrev ratio : Fin 19 := 4
private abbrev degree : Fin 19 := 5
private abbrev lanes : Fin 19 := 6
private abbrev childDegree : Fin 19 := 7
private abbrev query : Fin 19 := 8
private abbrev one : Fin 19 := 9
private abbrev stride : Fin 19 := 10
private abbrev orient : Fin 19 := 11
private abbrev ptr : Fin 19 := 12
private abbrev scratch : Fin 19 := 13
private abbrev oldPosition : Fin 19 := 14

/-- The numbered departure dart used for the width lookup. -/
abbrev dart : Fin 19 := 15

/-- The actual width of the old half-wire. -/
abbrev fieldWidth : Fin 19 := 16

/-- Ordinal in the local prepared record tape, after the child half-wire prefix. -/
abbrev record : Fin 19 := 17

/-- Ordinal in the global old half-wire tape, keeping the local orientation. -/
abbrev halfWire : Fin 19 := 18

private def decode : Code .exact 19 := ram_exact[
  stride ← degree + degree; scratch ← query / stride; orient ← query % stride;
  record ← childDegree + childDegree; record ← record + query;
  ptr ← vertex * ratio; ptr ← ptr + scratch; ptr ← ptr + ptr; ptr ← ptr + one;
  ptr ← owners + ptr; oldPosition ← *ptr;
  scratch ← oldPosition / lanes; ptr ← oldPosition % lanes;
  scratch ← scratch * degree; dart ← orient % degree; dart ← scratch + dart;
  dart ← dart * lanes; dart ← dart + ptr;
  halfWire ← oldPosition * stride; halfWire ← halfWire + orient]

private def route : Code .exact 19 := .branch (.lt orient degree)
  (.op (.copy dart dart))
  (ram_exact[ptr ← inverse + dart; dart ← *ptr])

private def readWidth : Code .exact 19 := ram_exact[ptr ← widths + dart; fieldWidth ← *ptr]

/-- Fixed lookup for a single record of the old half-wire bank. -/
def code : Code .exact 19 := .seq decode (.seq route readWidth)

/-- Supply the physical old-bank ordinal and the public table constants. -/
@[expose] def initial (T : Arrays) (site ownersPerSite d h out atRow : ℕ)
    (mem : ℕ → ℕ) : Data 19 :=
  ⟨![T.owners, T.widths, T.inverse, site, ownersPerSite, d, h, out, atRow, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- Reinsert an old numbered position's dart slot. -/
def dartWord (d h u slot : ℕ) : ℕ := (u / h * d + slot) * h + u % h

private theorem position_decode {n bits : ℕ} (v : NumberedPosition n bits) :
    let u := (positionNumber n bits v).val
    u / 2 ^ bits = v.fst.val ∧ u % 2 ^ bits = (equivFin bits v.snd).val := by
  obtain ⟨x, g⟩ := v
  change ((equivFin bits g).val + 2 ^ bits * x.val) / 2 ^ bits = x.val ∧
    ((equivFin bits g).val + 2 ^ bits * x.val) % 2 ^ bits = (equivFin bits g).val
  simp [Nat.add_mul_div_left _ _ (Nat.two_pow_pos bits), Nat.div_eq_of_lt (equivFin bits g).isLt,
    Nat.mod_eq_of_lt (equivFin bits g).isLt]

/-- Inserting the local slot produces the exact old numbered dart. -/
theorem dartWord_arc {n d bits : ℕ} (v : NumberedPosition n bits) (slot : Fin d) :
    dartWord d (2 ^ bits) (positionNumber n bits v).val slot.val =
      (arcNumber n d bits ((v.fst, slot), v.snd)).val := by
  obtain ⟨hq, hr⟩ := position_decode v
  unfold dartWord
  rw [hq, hr]
  change (v.fst.val * d + slot.val) * 2 ^ bits + (equivFin bits v.snd).val =
    (equivFin bits v.snd).val + 2 ^ bits * (slot.val + d * v.fst.val)
  ring

/-- A single public bound supplies the intermediate address and index bounds. -/
structure Room (w : ℕ) (T : Arrays) (oldSites newSites ownersPerSite d h out : ℕ) : Prop where
  ownerEnd : Fits w (T.owners + 2 * (newSites * ownersPerSite))
  widthEnd : Fits w (T.widths + oldSites * d)
  inverseEnd : Fits w (T.inverse + oldSites * d)
  originalEnd : Fits w (oldSites * (d + d))
  recordEnd : Fits w (out + out + ownersPerSite * (d + d))

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {K : Type} (N : A.Network K)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "SiteCount" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "Q" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j

/-- Look up a selected old record from its grouped placement row and the actual inverse route. -/
theorem exec {w : ℕ} (T : Arrays) (mem : ℕ → ℕ) (v : Fin SiteCount) (i : Fin Q)
    (s : Fin D ⊕ Fin D)
    (ownerAt : mem (T.owners + 2 * (v.val * Q + i.val) + 1) =
      (positionNumber _ _ (step.sourceNumber v i).val).val)
    (oldWidths : ∀ e, mem (T.widths + (arcNumber _ _ _ e).val) = N.width e)
    (oldInverse : ∀ e : Arc n D (shrinkBits j r), mem (T.inverse + (arcNumber _ _ _ e).val) =
      (arcNumber _ _ _ (A.route.symm e)).val)
    (room : Room w T (n * H) SiteCount Q D H out) :
    let u := (step.sourceNumber v i).val
    let a := A.halfArc u s
    let slot := (finSumFinEquiv s).val
    let index := i.val * (D + D) + slot
    ∃ y, ExecWithin w code (initial T v.val Q D H out index mem) y 26 ∧
      y.regs record = out + out + index ∧
      y.regs halfWire = (positionNumber _ _ u).val * (D + D) + slot ∧
      y.regs dart = (arcNumber _ _ _ a).val ∧ y.regs fieldWidth = N.width a ∧
      y.mem = mem := by
  intro u a slot index
  let dyn := D + D
  let p := (positionNumber n (shrinkBits j r) u).val
  let localSlot : Fin D := s.elim id id
  let e : Arc n D (shrinkBits j r) := ((u.fst, localSlot), u.snd)
  let d := (arcNumber n D (shrinkBits j r) e).val
  let row := v.val * Q + i.val
  let addr := T.owners + 2 * row + 1
  let rank := out + out + index
  let half := p * dyn + slot
  let x := initial T v.val Q D H out index mem
  have dp : 0 < D := Nat.two_pow_pos _
  have hp : 0 < H := Nat.two_pow_pos _
  have sp : 0 < dyn := by omega
  have slotLt : slot < dyn := Fin.isLt (finSumFinEquiv s)
  have idxDiv : index / dyn = i.val := by
    change (i.val * dyn + slot) / dyn = i.val
    rw [Nat.mul_comm i.val, Nat.mul_add_div sp, Nat.div_eq_of_lt slotLt, Nat.add_zero]
  have idxMod : index % dyn = slot := by
    change (i.val * dyn + slot) % dyn = slot
    rw [Nat.mul_comm i.val, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt slotLt]
  have physicalSlot : slot % D = localSlot.val := by
    cases s with
    | inl k =>
      change k.val % D = k.val
      exact Nat.mod_eq_of_lt k.isLt
    | inr k =>
      change (D + k.val) % D = k.val
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
  have dvdLt {m : ℕ} (z : Fin m) : z.val * dyn + slot < m * dyn := by
    simpa only [Nat.mul_comm dyn] using Nat.mul_add_lt_mul_of_lt_of_lt z.isLt slotLt
  have rankFit : Fits w rank :=
    room.recordEnd.of_le (Nat.add_le_add_left (dvdLt i).le _)
  have startFit : Fits w (out + out) := rankFit.of_le (Nat.le_add_right ..)
  have rowLt : row < SiteCount * Q := by
    simpa only [Nat.mul_comm Q] using Nat.mul_add_lt_mul_of_lt_of_lt v.isLt i.isLt
  have addrBound : addr ≤ T.owners + 2 * (SiteCount * Q) := by omega
  have addrFit : Fits w addr := room.ownerEnd.of_le addrBound
  have doubleFit : Fits w (row + row) := addrFit.of_le (by dsimp [addr]; omega)
  have offFit : Fits w (row + row + 1) := addrFit.of_le (by dsimp [addr]; omega)
  have rowFit : Fits w row := doubleFit.of_le (Nat.le_add_right ..)
  have rowStartFit : Fits w (v.val * Q) := rowFit.of_le (Nat.le_add_right ..)
  have slotFit : Fits w slot := room.originalEnd.of_le ((Nat.le_add_left ..).trans (dvdLt
    (positionNumber n (shrinkBits j r) u)).le)
  have divisorFit : Fits w dyn := room.recordEnd.of_le ((Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.two_pow_pos _) dp)).trans (Nat.le_add_left ..))
  have ownerIdxFit : Fits w i.val := rowFit.of_le (Nat.le_add_left ..)
  have atAddr : mem addr = p := ownerAt
  have pLt : p < n * H := (positionNumber _ _ u).isLt
  have pFit : Fits w p := room.widthEnd.of_le
    ((pLt.le.trans (Nat.le_mul_of_pos_right _ dp)).trans (Nat.le_add_left ..))
  have qFit : Fits w (p / H) := pFit.of_le (Nat.div_le_self ..)
  have remFit : Fits w (p % H) := pFit.of_le (Nat.mod_le ..)
  have atDart : (p / H * D + localSlot.val) * H + p % H = d := dartWord_arc u localSlot
  have arcLt (a : Arc n D (shrinkBits j r)) : (arcNumber _ _ _ a).val < (n * H) * D :=
    (arcNumber _ _ _ a).isLt.trans_eq (Nat.mul_right_comm ..)
  have dartFit : Fits w d := room.widthEnd.of_le ((arcLt e).le.trans (Nat.le_add_left ..))
  have offsetFit : Fits w ((p / H * D + localSlot.val) * H) :=
    dartFit.of_le ((Nat.le_add_right ..).trans_eq atDart)
  have blockFit : Fits w (p / H * D + localSlot.val) :=
    offsetFit.of_le (Nat.le_mul_of_pos_right _ hp)
  have nodeFit : Fits w (p / H * D) := blockFit.of_le (Nat.le_add_right ..)
  have localFit : Fits w localSlot.val := blockFit.of_le (Nat.le_add_left ..)
  have halfFit : Fits w half := room.originalEnd.of_le (dvdLt
    (positionNumber n (shrinkBits j r) u)).le
  have halfStartFit : Fits w (p * dyn) := halfFit.of_le (Nat.le_add_right ..)
  have nextAddr : T.owners + (row + row + 1) = addr := by dsimp [addr]; omega
  obtain ⟨y, first, ymem, yslot, yorder, yhalf, ydart⟩ :
      ∃ y, ExecWithin w decode x y 20 ∧ y.mem = mem ∧ y.regs orient = slot ∧
        y.regs record = rank ∧ y.regs halfWire = half ∧ y.regs dart = d := by
    wram_exec [decode, x, initial, Matrix.cons_val, owners, vertex, ratio, degree, lanes,
      childDegree, query, one, show D + D = dyn from rfl,
      divisorFit, Nat.ne_of_gt sp, idxDiv, idxMod, ownerIdxFit, slotFit, startFit, rankFit,
      rowStartFit, show v.val * Q + i.val = row from rfl, rowFit, doubleFit, offFit, nextAddr,
      addrFit, atAddr, Nat.ne_of_gt hp, qFit, remFit, nodeFit,
      Nat.ne_of_gt dp, physicalSlot, localFit, blockFit, offsetFit, atDart, dartFit,
      halfStartFit, halfFit]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have yDegree : y.regs degree = D := first.regs_eq (by decide)
  have yinverse : y.regs inverse = T.inverse := first.regs_eq (by decide)
  have iFit : Fits w (T.inverse + d) := room.inverseEnd.of_le (Nat.add_le_add_left (arcLt e).le _)
  obtain ⟨z, second, zmem, readDart⟩ :
      ∃ z, ExecWithin w route y z 4 ∧ z.mem = mem ∧ z.regs dart = (arcNumber _ _ _ a).val := by
    apply WP.exists_execWithin
    cases s with
    | inl k =>
      have less : y.regs orient < y.regs degree := by
        rw [yslot, yDegree]
        exact k.isLt
      wram_exec [route, less]
      exact ⟨ymem, ydart⟩
    | inr k =>
      have notLess : ¬ y.regs orient < y.regs degree := by
        rw [yslot, yDegree]
        exact Nat.not_lt_of_le (Nat.le_add_right ..)
      have atInv : y.mem (T.inverse + d) = (arcNumber _ _ _ a).val := by
        rw [ymem]
        exact oldInverse e
      wram_exec [route, notLess, yinverse, ydart, iFit, atInv]
      exact ⟨ymem, rfl⟩
  have zWidths : z.regs widths = T.widths := (first.seq second).regs_eq (by decide)
  have readFit : Fits w (T.widths + (arcNumber _ _ _ a).val) :=
    room.widthEnd.of_le (Nat.add_le_add_left (arcLt a).le _)
  have read : z.mem (T.widths + (arcNumber _ _ _ a).val) = N.width a := by rw [zmem, oldWidths]
  obtain ⟨last, run, lastMem, lastWidth⟩ :
      ∃ last, ExecWithin w readWidth z last 2 ∧ last.mem = mem ∧ last.regs fieldWidth = N.width a :=
    WP.exists_execWithin (by
      wram_exec [readWidth, zWidths, readDart, readFit, read]
      exact ⟨zmem, rfl⟩)
  exact ⟨last, first.seq (second.seq run),
    ((second.seq run).regs_eq (by decide)).trans yorder,
    ((second.seq run).regs_eq (by decide)).trans yhalf,
    (run.regs_eq (by decide)).trans readDart, lastWidth, lastMem⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedOldHalf

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOldVisits
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOldHalf

/-!
# Enumerate the actual child departure and arrival visits

Both orientations read the same outgoing indexed child assignment. Arrival
visits first invert the actual numbered child rotation.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedChildVisits

open WordRAM Geometry SixPartyLayout

/-- The numbered child input tables used by both orientations. -/
structure Tables where
  inverse : ℕ
  raw : ℕ
  widths : ℕ

private abbrev cursor : Fin 17 := 0
private abbrev stop : Fin 17 := 1
private abbrev dest : Fin 17 := 2
private abbrev siteNumber : Fin 17 := 3
private abbrev degree : Fin 17 := 4
private abbrev lanes : Fin 17 := 5
private abbrev inverse : Fin 17 := 6
private abbrev rawBase : Fin 17 := 7
private abbrev widthBase : Fin 17 := 8
private abbrev one : Fin 17 := 9
private abbrev scratch : Fin 17 := 10
private abbrev suffix : Fin 17 := 11
private abbrev arc : Fin 17 := 12
private abbrev ptr : Fin 17 := 13
private abbrev raw : Fin 17 := 14
private abbrev width : Fin 17 := 15

private def decode : Code .exact 17 := ram_exact[
  scratch ← cursor % degree; arc ← siteNumber / lanes; suffix ← siteNumber % lanes;
  arc ← arc * degree; arc ← arc + scratch; arc ← arc * lanes; arc ← arc + suffix]

private def orient : Code .exact 17 := .branch (.lt cursor degree)
  (.op (.copy arc arc)) (ram_exact[ptr ← inverse + arc; arc ← *ptr])

private def write : Code .exact 17 := ram_exact[
  ptr ← rawBase + arc; raw ← *ptr;
  ptr ← widthBase + arc; width ← *ptr;
  *dest ← cursor; dest ← dest + one; *dest ← raw; dest ← dest + one;
  *dest ← width; dest ← dest + one; cursor ← cursor + one]

private def visit : Code .exact 17 := .seq decode (.seq orient write)

/-- Fixed code for the full numbered child half-wire prefix. -/
def code : Code .exact 17 := .loop (.lt cursor stop) visit

/-- The selected numbered position and child graph tables. -/
@[expose] def initial (T : Tables) (site d h base : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  ⟨![0, d + d, base, site, d, h, T.inverse, T.raw, T.widths, 1, 0, 0, 0, 0, 0, 0, 0], mem⟩

private def Fixed (x : Data 17) (T : Tables) (site d h : ℕ) : Prop :=
  x.regs stop = d + d ∧ x.regs siteNumber = site ∧ x.regs degree = d ∧ x.regs lanes = h ∧
  x.regs inverse = T.inverse ∧ x.regs rawBase = T.raw ∧ x.regs widthBase = T.widths ∧ x.regs one = 1

variable {n d r : ℕ} {B : Level n d r} {K : Type} (M : B.Network K)

/-- The literal three columns for the actual numbered child half-wire. -/
def words (T : Tables) (v : NumberedPosition n r) (mem : ℕ → ℕ) (i : Fin (d + d)) :
    Fin 3 → ℕ :=
  let a := B.halfArc v (finSumFinEquiv.symm i)
  ![i.val, mem (T.raw + (arcNumber n d r a).val), M.width a]

-- Decode the real arc, read its live orientation and use its outgoing raw assignment.
private theorem visit_exec {w dst : ℕ} (T : Tables) (v : NumberedPosition n r)
    (s : Fin d ⊕ Fin d) (x : Data 17)
    (pub : Fixed x T (positionNumber n r v).val d (2 ^ r))
    (atCursor : x.regs cursor = (finSumFinEquiv s).val) (atDest : x.regs dest = dst)
    (inverseAt : ∀ e, x.mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, x.mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (invFit : Fits w (T.inverse + n * d * 2 ^ r))
    (rawFit : Fits w (T.raw + n * d * 2 ^ r))
    (widthFit : Fits w (T.widths + n * d * 2 ^ r))
    (outFit : Fits w (dst + 3)) (nextFit : Fits w ((finSumFinEquiv s).val + 1)) :
    ∃ y, ExecWithin w visit x y 22 ∧ Fixed y T (positionNumber n r v).val d (2 ^ r) ∧
      y.regs cursor = (finSumFinEquiv s).val + 1 ∧ y.regs dest = dst + 3 ∧
      y.mem = writeWords x.mem dst (words M T v x.mem (finSumFinEquiv s)) := by
  obtain ⟨stopAt, siteAt, degreeAt, lanesAt, inverseBase, rawAt, widthsAt, oneAt⟩ := pub
  let i := (finSumFinEquiv s).val
  let k : Fin d := s.elim id id
  let e : Arc n d r := ((v.fst, k), v.snd)
  let departure := B.halfArc v s
  let eNum := (arcNumber n d r e).val
  let aNum := (arcNumber n d r departure).val
  let p := (positionNumber n r v).val
  let h := 2 ^ r
  have dp : 0 < d := Nat.zero_lt_of_lt k.isLt
  have hp : 0 < h := Nat.two_pow_pos _
  have pLt := (positionNumber n r v).isLt
  have eLt := (arcNumber n d r e).isLt
  have aLt := (arcNumber n d r departure).isLt
  have star : i % d = k.val := by
    cases s with
    | inl slot => exact Nat.mod_eq_of_lt slot.isLt
    | inr slot =>
      change (d + slot.val) % d = slot.val
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt slot.isLt]
  have eql : (p / h * d + k.val) * h + p % h = eNum := by
    have read := NativePreparedOldHalf.dartWord_arc v k
    unfold NativePreparedOldHalf.dartWord at read
    exact read
  have numeric : Fits w (n * d * h) := widthFit.of_le (Nat.le_add_left ..)
  have siteFit : Fits w p := numeric.of_le (by
    have le := Nat.le_mul_of_pos_right (n * h) dp
    have swap : n * h * d = n * d * h := by ring
    rw [swap] at le
    exact pLt.le.trans le)
  have qFit : Fits w (p / h) := siteFit.of_le (Nat.div_le_self ..)
  have remFit : Fits w (p % h) := siteFit.of_le (Nat.mod_le ..)
  have endFit : Fits w eNum := numeric.of_le eLt.le
  have productFit : Fits w ((p / h * d + k.val) * h) :=
    endFit.of_le ((Nat.le_add_right ..).trans_eq eql)
  have blockFit : Fits w (p / h * d + k.val) :=
    productFit.of_le (Nat.le_mul_of_pos_right _ hp)
  have scaledFit : Fits w (p / h * d) := blockFit.of_le (Nat.le_add_right ..)
  have kFit : Fits w k.val := blockFit.of_le (Nat.le_add_left ..)
  have productFit' : Fits w ((p / h * d + i % d) * h) := by rw [star]; exact productFit
  have endFit' : Fits w ((p / h * d + i % d) * h + p % h) := by
    rw [star, eql]
    exact endFit
  obtain ⟨z, runDecode, decoded, zMem⟩ : ∃ z, ExecWithin w decode x z 7 ∧
      z.regs arc = eNum ∧ z.mem = x.mem := by
    wram_exec [decode, atCursor, siteAt, lanesAt, degreeAt, dp, hp, star, eql,
      qFit, remFit, endFit, productFit, productFit', endFit', blockFit, scaledFit, kFit]
    refine ⟨?_, rfl⟩
    change (p / h * d + i % d) * h + p % h = eNum
    rw [star]
    exact eql
  let kept (a : Fin 17) (small : a.val < 10) : z.regs a = x.regs a :=
    runDecode.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun a => a.val < 10) (by decide) a small)
  obtain ⟨u, runOrient, perArc, uMem, frame⟩ : ∃ u, ExecWithin w orient z u 4 ∧
      u.regs arc = aNum ∧ u.mem = x.mem ∧ ∀ a, a.val < 10 → u.regs a = x.regs a := by
    have cursorAt : z.regs cursor = i := (kept cursor (by decide)).trans atCursor
    have degreeAt' : z.regs degree = d := (kept degree (by decide)).trans degreeAt
    have inverseAt' : z.regs inverse = T.inverse := (kept inverse (by decide)).trans inverseBase
    have intFit := invFit.of_le (Nat.add_le_add_left eLt.le _)
    have table : x.mem (T.inverse + eNum) = (arcNumber n d r (B.route.symm e)).val :=
      inverseAt e
    have safe (u : Data 17) (run : ExecWithin w orient z u 4) (reg : Fin 17)
        (small : reg.val < 10) : u.regs reg = x.regs reg :=
      (run.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun a => a.val < 10) (by decide) reg small)).trans (kept reg small)
    cases s with
    | inl slot =>
      have guard : (Cond.lt cursor degree).Holds z := by
        change z.regs cursor < z.regs degree
        rw [cursorAt, degreeAt']
        exact slot.isLt
      have run : ExecWithin w orient z z 4 := (ExecWithin.branch_pos guard
        ExecWithin.copy_self).mono (by decide)
      exact ⟨z, run, decoded, zMem, safe z run⟩
    | inr slot =>
      have guard : ¬(Cond.lt cursor degree).Holds z := by
        change ¬z.regs cursor < z.regs degree
        rw [cursorAt, degreeAt']
        change ¬d + slot.val < d
        omega
      let u := (z.set ptr (T.inverse + eNum)).set arc (arcNumber n d r (B.route.symm e)).val
      have ins : ExecWithin w (ram_exact[ptr ← inverse + arc; arc ← *ptr]) z u 2 := by
        wram_exec [inverseAt', decoded, zMem, table, intFit, u]
      have run : ExecWithin w orient z u 4 := ExecWithin.branch_neg guard ins
      exact ⟨u, run, rfl, zMem, safe u run⟩
  have atRows : u.regs dest = dst := (frame dest (by decide)).trans atDest
  have atIndex : u.regs cursor = i := (frame cursor (by decide)).trans atCursor
  have oneAt' : u.regs one = 1 := (frame one (by decide)).trans oneAt
  have rawAt' : u.regs rawBase = T.raw := (frame rawBase (by decide)).trans rawAt
  have widthAt' : u.regs widthBase = T.widths := (frame widthBase (by decide)).trans widthsAt
  have rawEnd := rawFit.of_le (Nat.add_le_add_left aLt.le _)
  have widthEnd := widthFit.of_le (Nat.add_le_add_left aLt.le _)
  have len : x.mem (T.widths + aNum) = M.width departure := widthAt departure
  have next1 := outFit.of_le (show dst + 1 ≤ dst + 3 by omega)
  have next2 := outFit.of_le (show dst + 2 ≤ dst + 3 by omega)
  obtain ⟨y, runWrite, yCursor, yDest, memory⟩ : ∃ y, ExecWithin w write u y 11 ∧
      y.regs cursor = i + 1 ∧ y.regs dest = dst + 3 ∧
      y.mem = writeWords x.mem dst (words M T v x.mem (finSumFinEquiv s)) := by
    wram_exec [write, atRows, atIndex, oneAt', rawAt', widthAt', perArc, uMem, len,
      rawEnd, widthEnd, next1, next2, outFit, nextFit, Nat.add_assoc]
    refine ⟨rfl, rfl, ?_⟩
    change writeWords u.mem dst ![i, x.mem (T.raw + aNum), M.width departure] = _
    rw [uMem, words, Equiv.symm_apply_apply]
  have kept' (a : Fin 17) (small : a.val = 1 ∨ 3 ≤ a.val ∧ a.val ≤ 9) :
      y.regs a = x.regs a :=
    (runWrite.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun a => a.val = 1 ∨ 3 ≤ a.val ∧ a.val ≤ 9) (by decide) a small)).trans
      (frame a (by omega))
  refine ⟨y, runDecode.seq (runOrient.seq runWrite), ?_, yCursor, yDest, memory⟩
  exact ⟨(kept' stop (by decide)).trans stopAt, (kept' siteNumber (by decide)).trans siteAt,
    (kept' degree (by decide)).trans degreeAt, (kept' lanes (by decide)).trans lanesAt,
    (kept' inverse (by decide)).trans inverseBase, (kept' rawBase (by decide)).trans rawAt,
    (kept' widthBase (by decide)).trans widthsAt, (kept' one (by decide)).trans oneAt⟩

-- Each physical child visit is emitted once, including incoming and zero-width slots.
/-- Produce the complete actual numbered child prefix from the physical input tables. -/
private theorem exec_disjoint_inverse {w base : ℕ} (T : Tables) (v : NumberedPosition n r)
    (mem : ℕ → ℕ)
    (inverseAt : ∀ e, mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (inverseOutside : T.inverse + n * d * 2 ^ r ≤ base ∨
      base + 3 * (d + d) ≤ T.inverse)
    (rawBefore : T.raw + n * d * 2 ^ r ≤ base)
    (widthBefore : T.widths + n * d * 2 ^ r ≤ base)
    (inverseRoom : Fits w (T.inverse + n * d * 2 ^ r))
    (room : Fits w (base + 3 * (d + d))) :
    ∃ y, ExecWithin w code (initial T (positionNumber n r v).val d (2 ^ r) base mem) y
        (24 * (d + d) + 2) ∧
      (∀ (i : Fin (d + d)) (k : Fin 3),
        y.mem (base + 3 * i.val + k.val) = words M T v mem i k) ∧
      ∀ a, a < base ∨ base + 3 * (d + d) ≤ a → y.mem a = mem a := by
  let x := initial T (positionNumber n r v).val d (2 ^ r) base mem
  let state (z : Data 17) := Fixed z T (positionNumber n r v).val d (2 ^ r) ∧
    z.regs dest = base + 3 * z.regs cursor
  refine ExecWithin.loop_writeWords (ticks := 22) visit cursor stop x base mem (words M T v mem)
    state ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ rfl rfl (fun _ ok => ok.1.1) ?_
  intro z ok frame go
  obtain ⟨fixed, atDest⟩ := ok
  let i : Fin (d + d) := ⟨z.regs cursor, go⟩
  let s : Fin d ⊕ Fin d := finSumFinEquiv.symm i
  let dst := base + 3 * i.val
  have iLt := i.isLt
  have index : finSumFinEquiv s = i := finSumFinEquiv.apply_symm_apply i
  have atIndex : z.regs cursor = (finSumFinEquiv s).val := congrArg Fin.val index.symm
  have inverseRead (e : Arc n d r) : z.mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val :=
    (frame _ (inverseOutside.imp
      ((Nat.add_lt_add_left (arcNumber n d r e).isLt _).trans_le ·)
      (·.trans (Nat.le_add_right ..)))).trans (inverseAt e)
  have widthRead (e : Arc n d r) : z.mem (T.widths + (arcNumber n d r e).val) = M.width e :=
    (frame _ (Or.inl ((Nat.add_lt_add_left (arcNumber n d r e).isLt _).trans_le
      widthBefore))).trans (widthAt e)
  obtain ⟨y, run, fixed', yIndex, yDest, memory⟩ := visit_exec M T v s z fixed atIndex
    atDest inverseRead widthRead inverseRoom
    (room.of_le (rawBefore.trans (Nat.le_add_right ..)))
    (room.of_le (widthBefore.trans (Nat.le_add_right ..)))
    (room.of_le (by omega)) (room.of_le (by rw [index]; omega))
  rw [index] at yIndex memory
  have written : y.mem = writeWords z.mem dst (words M T v mem i) := by
    rw [memory]
    dsimp only [words]
    rw [frame _ (Or.inl ((Nat.add_lt_add_left (arcNumber n d r
      (B.halfArc v (finSumFinEquiv.symm i))).isLt _).trans_le rawBefore))]
  refine ⟨y, run, ⟨fixed', ?_⟩, yIndex, written⟩
  rw [yDest, yIndex]
  omega

/-- Produce the numbered child rows when all source arrays occupy the prefix. -/
theorem exec {w base : ℕ} (T : Tables) (v : NumberedPosition n r) (mem : ℕ → ℕ)
    (inverseAt : ∀ e, mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (inverseBefore : T.inverse + n * d * 2 ^ r ≤ base)
    (rawBefore : T.raw + n * d * 2 ^ r ≤ base)
    (widthBefore : T.widths + n * d * 2 ^ r ≤ base)
    (room : Fits w (base + 3 * (d + d))) :
    ∃ y, ExecWithin w code (initial T (positionNumber n r v).val d (2 ^ r) base mem) y
        (24 * (d + d) + 2) ∧
      (∀ (i : Fin (d + d)) (k : Fin 3),
        y.mem (base + 3 * i.val + k.val) = words M T v mem i k) ∧
      ∀ a, a < base ∨ base + 3 * (d + d) ≤ a → y.mem a = mem a :=
  exec_disjoint_inverse M T v mem inverseAt widthAt (.inl inverseBefore) rawBefore widthBefore
    (room.of_le (inverseBefore.trans (Nat.le_add_right ..))) room

end NativePreparedChildVisits
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

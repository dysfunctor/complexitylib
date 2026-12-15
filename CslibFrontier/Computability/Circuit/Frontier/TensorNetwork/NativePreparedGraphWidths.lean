/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedProjection
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedProjection
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOldHalf
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape

/-!
# Native widths of the exact fields in the compact choice input

The old oriented table decodes an original numbered vertex and slot.
An incoming slot reads the width at its inverse-routed departure. The
absorbed table reads the selected original four supply columns.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedGraphWidths

open Geometry SixPartyLayout NativeMotifInput WordRAM
open WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

private abbrev atRow : Fin 13 := 0
private abbrev widths : Fin 13 := 1
private abbrev inverse : Fin 13 := 2
private abbrev degree : Fin 13 := 3
private abbrev lanes : Fin 13 := 4
private abbrev stride : Fin 13 := 5
private abbrev pos : Fin 13 := 6
private abbrev side : Fin 13 := 7
private abbrev portNo : Fin 13 := 8
private abbrev dart : Fin 13 := 9
private abbrev lane : Fin 13 := 10
private abbrev addr : Fin 13 := 11
private abbrev value : Fin 13 := 12

private def decode : Code .exact 13 := ram_exact[
  stride ← degree + degree; pos ← atRow / stride; side ← atRow % stride;
  portNo ← side % degree; dart ← pos / lanes; lane ← pos % lanes;
  dart ← dart * degree; dart ← dart + portNo; dart ← dart * lanes; dart ← dart + lane]

private def reverse : Code .exact 13 := .branch (.lt side degree)
  (.op (.copy dart dart)) (ram_exact[addr ← inverse + dart; dart ← *addr])

private def read : Code .exact 13 := ram_exact[addr ← widths + dart; value ← *addr]

private def scalar : Code .exact 13 := .seq decode (.seq reverse read)

private def params (wb ib d h : ℕ) : Fin 13 → ℕ :=
  ![0, wb, ib, d, h, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Fixed producer of every original oriented half-wire width. -/
def oldCode : Code .exact 30 := OutputTape.loop scalar atRow value

/-- Actual old numbered width and inverse-route banks are the only input tables. -/
def oldInitial (wb ib d h dest count : ℕ) (mem : ℕ → ℕ) : Data 30 :=
  OutputTape.initial (params wb ib d h) atRow dest count mem

section Oriented

variable {K : Type} {n d bits : ℕ} {A : Level n d bits}
  (N : A.Network K)

local notation "H" => 2 ^ bits
local notation "Arcs" => n * d * H
local notation "OldSites" => n * H
local notation "Count" => OldSites * (d + d)
local notation "Half" => NumberedPosition n bits × (Fin d ⊕ Fin d)
local notation "Tape" => orientedHalfTape N

private theorem old_lookup {w wb ib : ℕ} (i : Fin Count) (mem : ℕ → ℕ)
    (unsigned : ∀ e : Arc n d bits,
      mem (wb + (arcNumber n d bits e).val) = N.width e)
    (route : ∀ e : Arc n d bits,
      mem (ib + (arcNumber n d bits e).val) =
        (arcNumber n d bits (A.route.symm e)).val)
    (counts : Fits w Count) (dRoom : Fits w (d + d))
    (widthRoom : Fits w (wb + Arcs)) (invRoom : Fits w (ib + Arcs)) :
    ∃ y, ExecWithin w scalar ⟨Function.update (params wb ib d H) atRow i.val, mem⟩ y 16 ∧
      y.mem = mem ∧ y.regs value = (Tape).lengths i := by
  let x : Data 13 := ⟨Function.update (params wb ib d H) atRow i.val, mem⟩
  let q : Half := (Tape).order.symm i
  let u := (positionNumber n bits q.fst).val
  let s := (finSumFinEquiv q.snd).val
  let t : Fin d := q.snd.elim id id
  let basic : Arc n d bits := ((q.fst.fst, t), q.fst.snd)
  let wanted := A.halfArc q.fst q.snd
  have index : i.val = u * (d + d) + s := by
    calc
      _ = ((Tape).order q).val := (congrArg Fin.val ((Tape).order.apply_symm_apply i)).symm
      _ = _ := by change _ + (d + d) * _ = _ * _ + _; ac_rfl
  have sLt : s < d + d := (finSumFinEquiv q.snd).isLt
  have iLt := i.isLt
  have uLt : u < OldSites := (positionNumber n bits q.fst).isLt
  have positive : 0 < d + d := by have := t.isLt; omega
  have qDiv : i.val / (d + d) = u := by
    rw [index, Nat.mul_comm u, Nat.mul_add_div positive, Nat.div_eq_of_lt sLt, Nat.add_zero]
  have qMod : i.val % (d + d) = s := by rw [index, Nat.mul_comm u, Nat.mul_add_mod,
    Nat.mod_eq_of_lt sLt]
  have slotEq : s % d = t.val := by
    change (finSumFinEquiv q.snd).val % d = (q.snd.elim id id).val
    cases q.snd with
    | inl z => change z.val % d = z.val; exact Nat.mod_eq_of_lt z.isLt
    | inr z =>
      change (d + z.val) % d = z.val
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt z.isLt]
  have arcEq : NativePreparedOldHalf.dartWord d H u t.val =
      (arcNumber n d bits basic).val :=
    NativePreparedOldHalf.dartWord_arc q.fst t
  have arcLt := (arcNumber n d bits basic).isLt
  have arcFit : Fits w (NativePreparedOldHalf.dartWord d H u t.val) :=
    widthRoom.of_le (by rw [arcEq]; omega)
  have uFit := counts.of_le (show u ≤ Count by
    exact uLt.le.trans (Nat.le_mul_of_pos_right _ positive))
  have sFit := dRoom.of_le sLt.le
  have tFit := dRoom.of_le (by have := t.isLt; omega : t.val ≤ d + d)
  have hPos : 0 < H := by positivity
  have d0 := uFit.of_le (Nat.div_le_self u H)
  have d1 := uFit.of_le (Nat.mod_le u H)
  have d2 : Fits w (u / H * d) := arcFit.of_le (by
    unfold NativePreparedOldHalf.dartWord
    calc
      _ ≤ u / H * d + t.val := Nat.le_add_right ..
      _ ≤ (u / H * d + t.val) * H := Nat.le_mul_of_pos_right _ hPos
      _ ≤ _ := Nat.le_add_right ..)
  have d3 : Fits w (u / H * d + t.val) := arcFit.of_le (by
    unfold NativePreparedOldHalf.dartWord
    exact (Nat.le_mul_of_pos_right _ hPos).trans (Nat.le_add_right ..))
  have d4 : Fits w ((u / H * d + t.val) * H) := arcFit.of_le (Nat.le_add_right ..)
  have input : x.regs atRow = i.val := rfl
  have dAt : x.regs degree = d := rfl
  have hAt : x.regs lanes = H := rfl
  obtain ⟨z, start, zs, zd, zm⟩ : ∃ z, ExecWithin w decode x z 10 ∧
      z.regs side = s ∧ z.regs dart = (arcNumber n d bits basic).val ∧
      z.mem = mem := by
    wram_exec [decode, input, dAt, hAt, qDiv, qMod, slotEq, dRoom, uFit, sFit, tFit,
      d0, d1, d2, d3, d4, arcFit, ← arcEq, NativePreparedOldHalf.dartWord]
    · exact ⟨rfl, arcEq, rfl⟩
    · exact arcFit
  have stable (k : Fin 13) (hk : k.val ≤ 4) : z.regs k = x.regs k :=
    start.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val ≤ 4) (by decide) k hk)
  have degreeAt : z.regs degree = d := (stable degree (by decide)).trans dAt
  have ibAt : z.regs inverse = ib := stable inverse (by decide)
  have wbAt : z.regs widths = wb := stable widths (by decide)
  have qRoute : ∃ p, ExecWithin w reverse z p 4 ∧
      p.mem = mem ∧ p.regs widths = wb ∧
        p.regs dart = (arcNumber n d bits wanted).val := by
    rcases sideEq : q.snd with slot | slot
    · have sEq : s = slot.val := by
        unfold s
        rw [sideEq]
        rfl
      have ok : (Cond.lt side degree).Holds z := by
        rw [Cond.holds_lt, degreeAt, zs, sEq]
        exact slot.isLt
      have eq : wanted = basic := by unfold wanted basic t; rw [sideEq]; rfl
      refine ⟨z, (ExecWithin.copy_self.branch_pos (neg := _) ok).mono (by decide),
        zm, wbAt, zd.trans (congrArg (fun a => (arcNumber n d bits a).val) eq.symm)⟩
    · have sEq : s = d + slot.val := by
        unfold s
        rw [sideEq]
        rfl
      have no : ¬(Cond.lt side degree).Holds z := by
        rw [Cond.holds_lt, degreeAt, zs, sEq]
        omega
      have eq : wanted = A.route.symm basic := by unfold wanted basic t; rw [sideEq]; rfl
      have fit := invRoom.of_le (by omega : ib + (arcNumber n d bits basic).val ≤ _)
      have inv : z.mem (ib + (arcNumber n d bits basic).val) =
          (arcNumber n d bits wanted).val := by
        rw [zm, eq]
        exact route basic
      let ops := ram_exact[addr ← inverse + dart; dart ← *addr]
      obtain ⟨p, run, pm, pw, pd⟩ : ∃ p, ExecWithin w ops z p 2 ∧ p.mem = mem ∧
          p.regs widths = wb ∧ p.regs dart = (arcNumber n d bits wanted).val := by
        wram_exec [ops, ibAt, zd, fit, zm, wbAt, inv]
        exact ⟨zm, wbAt, rfl⟩
      exact ⟨p, run.branch_neg (pos := _) no, pm, pw, pd⟩
  obtain ⟨p, reverseRun, pm, pw, pd⟩ := qRoute
  have cap := (arcNumber n d bits wanted).isLt
  have addrFit := widthRoom.of_le (by omega : wb + (arcNumber n d bits wanted).val ≤ _)
  have source : p.mem (wb + (arcNumber n d bits wanted).val) = N.width wanted :=
    (congrFun pm _).trans (unsigned wanted)
  obtain ⟨y, finish, ym, hvalue⟩ : ∃ y, ExecWithin w read p y 2 ∧
      y.mem = mem ∧ y.regs value = N.width wanted := by
    wram_exec [read, pw, pd, addrFit, pm, source]
    exact ⟨pm, rfl⟩
  exact ⟨y, start.seq (reverseRun.seq finish), ym, hvalue⟩

/-- Write oriented widths with each input table on either side of the output interval. -/
theorem oriented_exec_disjoint {w wb ib dest : ℕ} (mem : ℕ → ℕ)
    (unsigned : ∀ e : Arc n d bits,
      mem (wb + (arcNumber n d bits e).val) = N.width e)
    (route : ∀ e : Arc n d bits,
      mem (ib + (arcNumber n d bits e).val) =
        (arcNumber n d bits (A.route.symm e)).val)
    (widthsApart : wb + Arcs ≤ dest ∨ dest + Count ≤ wb)
    (inverseApart : ib + Arcs ≤ dest ∨ dest + Count ≤ ib)
    (widthRoom : Fits w (wb + Arcs)) (invRoom : Fits w (ib + Arcs))
    (dRoom : Fits w (d + d)) (room : Fits w (dest + Count)) :
    ∃ y, ExecWithin w oldCode (oldInitial wb ib d H dest Count mem) y (35 * Count + 2) ∧
      (∀ i : Fin Count, y.mem (dest + i.val) = (Tape).lengths i) ∧
      ∀ a, a < dest ∨ dest + Count ≤ a → y.mem a = mem a := by
  have outside {base : ℕ} (apart : base + Arcs ≤ dest ∨ dest + Count ≤ base)
      (i : Fin Arcs) : base + i.val < dest ∨ dest + Count ≤ base + i.val :=
    apart.imp (fun early => (Nat.add_lt_add_left i.isLt _).trans_le early)
      (fun late => late.trans (Nat.le_add_right ..))
  refine OutputTape.loop_exec_framed (ticks := 16) scalar (params wb ib d H)
    atRow value dest Count mem (Tape).lengths ?_ room
  intro m i hm
  have widths' (e : Arc n d bits) :=
    (hm _ (outside widthsApart (arcNumber n d bits e))).trans (unsigned e)
  have route' (e : Arc n d bits) :=
    (hm _ (outside inverseApart (arcNumber n d bits e))).trans (route e)
  exact old_lookup N i m widths' route' (room.of_le (Nat.le_add_left ..)) dRoom widthRoom invRoom

/-- Write each site's outgoing and incoming widths at arbitrary degree and lane count. -/
theorem oriented_exec {w wb ib dest : ℕ} (mem : ℕ → ℕ)
    (unsigned : ∀ e : Arc n d bits,
      mem (wb + (arcNumber n d bits e).val) = N.width e)
    (route : ∀ e : Arc n d bits,
      mem (ib + (arcNumber n d bits e).val) =
        (arcNumber n d bits (A.route.symm e)).val)
    (before : wb + Arcs ≤ dest) (inverseBefore : ib + Arcs ≤ dest)
    (dRoom : Fits w (d + d)) (room : Fits w (dest + Count)) :
    ∃ y, ExecWithin w oldCode (oldInitial wb ib d H dest Count mem) y (35 * Count + 2) ∧
      (∀ i : Fin Count, y.mem (dest + i.val) = (Tape).lengths i) ∧
      ∀ a, a < dest ∨ dest + Count ≤ a → y.mem a = mem a :=
  oriented_exec_disjoint N mem unsigned route (.inl before) (.inl inverseBefore)
    (room.of_le (before.trans (Nat.le_add_right ..)))
    (room.of_le (inverseBefore.trans (Nat.le_add_right ..))) dRoom room

end Oriented

variable {K : Type} {n j r : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  (N : A.Network K)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Arcs" => n * D * H
local notation "OldSites" => n * H
local notation "Count" => OldSites * (D + D)
local notation "Tape" => oldChoiceTape N

/-- Generate the old-width premise of the fiber expansion directly from the numbered graph. -/
theorem old_exec {w wb ib dest : ℕ} (mem : ℕ → ℕ)
    (unsigned : ∀ e : Arc n D (shrinkBits j r),
      mem (wb + (arcNumber n D (shrinkBits j r) e).val) = N.width e)
    (route : ∀ e : Arc n D (shrinkBits j r),
      mem (ib + (arcNumber n D (shrinkBits j r) e).val) =
        (arcNumber n D (shrinkBits j r) (A.route.symm e)).val)
    (before : wb + Arcs ≤ dest) (inverseBefore : ib + Arcs ≤ dest)
    (dRoom : Fits w (D + D)) (room : Fits w (dest + Count)) :
    ∃ y, ExecWithin w oldCode (oldInitial wb ib D H dest Count mem) y (35 * Count + 2) ∧
      (∀ i : Fin Count, y.mem (dest + i.val) = (Tape).lengths i) ∧
      ∀ a, a < dest ∨ dest + Count ≤ a → y.mem a = mem a :=
  oriented_exec N mem unsigned route before inverseBefore dRoom room

private abbrev ai : Fin 9 := 0
private abbrev aw : Fin 9 := 1
private abbrev ag : Fin 9 := 2
private abbrev a4 : Fin 9 := 3
private abbrev a8 : Fin 9 := 4
private abbrev aq : Fin 9 := 5
private abbrev ac : Fin 9 := 6
private abbrev ad : Fin 9 := 7
private abbrev av : Fin 9 := 8

private def absorbedScalar : Code .exact 9 := ram_exact[
  aq ← ai / a4; aq ← aq * a8; ac ← ai % a4; ac ← ag + ac; ad ← aq + ac;
  ad ← aw + ad; av ← *ad]

private def absParams (widthBase group : ℕ) : Fin 9 → ℕ :=
  ![0, widthBase, group, 4, 8, 0, 0, 0, 0]

/-- Fixed copy of the selected four columns of each admitted supply width row. -/
def absorbedCode : Code .exact 22 := OutputTape.loop absorbedScalar 0 8

/-- Physical bases and the actual absorption-group offset. -/
def absorbedInitial (widthBase group dest count : ℕ) (mem : ℕ → ℕ) : Data 22 :=
  OutputTape.initial (absParams widthBase group) 0 dest count mem

private theorem absorbed_lookup {w wb group i width : ℕ} (mem : ℕ → ℕ)
    (atWidth : mem (wb + NativePreparedAbsorbedCopy.ordinal group i) = width)
    (room : Fits w (wb + NativePreparedAbsorbedCopy.ordinal group i)) (iFit : Fits w i) :
    ∃ y, ExecWithin w absorbedScalar ⟨Function.update (absParams wb group) ai i, mem⟩ y 7 ∧
      y.mem = mem ∧ y.regs av = width := by
  have sumFit := room.of_le (Nat.le_add_left .. : NativePreparedAbsorbedCopy.ordinal group i ≤ _)
  have result : mem (wb + (i / 4 * 8 + (group + i % 4))) = width := atWidth
  have row : Fits w (i / 4 * 8) := sumFit.of_le (Nat.le_add_right ..)
  have col : Fits w (group + i % 4) := sumFit.of_le (Nat.le_add_left ..)
  have divFit := iFit.of_le (Nat.div_le_self i 4)
  have modFit := iFit.of_le (Nat.mod_le i 4)
  wram_exec [absorbedScalar, absParams, Matrix.cons_val, ai, aw, ag, a4, a8, Function.update_self,
    Function.update_of_ne, row, col, sumFit, room, divFit, modFit,
    result, NativePreparedAbsorbedCopy.ordinal]
  all_goals first
    | exact sumFit
    | exact room
    | exact ⟨rfl, rfl⟩

variable {out : ℕ} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "Compact" => step.absorbedChoiceTape N term
local notation "GroupStart" => NativePreparedAbsorbedProjection.groupStart step.layout

/-- Generate the compact absorbed-width premise from the actual admitted supply widths. -/
theorem absorbed_exec {w wb dest : ℕ} (mem : ℕ → ℕ)
    (widthsAt : ∀ (i : Fin Motifs) (e : Supply),
      mem (wb + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e)
    (before : wb + Motifs * 8 ≤ dest) (room : Fits w (dest + Motifs * 4)) :
    ∃ y, ExecWithin w absorbedCode (absorbedInitial wb (GroupStart) dest (Motifs * 4) mem) y
        (22 * (Motifs * 4) + 2) ∧
      (∀ i : Fin (Motifs * 4), y.mem (dest + i.val) = (Compact).lengths i) ∧
      ∀ a, a < dest ∨ dest + Motifs * 4 ≤ a → y.mem a = mem a := by
  refine OutputTape.loop_exec_framed (ticks := 7) absorbedScalar (absParams wb (GroupStart))
    0 8 dest (Motifs * 4) mem (Compact).lengths ?_ room
  intro m i hm
  let k := i.val
  let q := (Compact).order.symm i
  let f := NativePreparedAbsorbedProjection.fullKey step q
  let L := step.supplyTape N term
  have orig : NativePreparedAbsorbedCopy.ordinal (GroupStart) k = (L.order f).val := by
    have eq := NativePreparedAbsorbedProjection.ordinal_fullKey step N term q
    rw [show (Compact).order q = i from (Compact).order.apply_symm_apply i] at eq
    exact eq
  have index : (L.order f).val =
      f.fst.val * 8 + (NativeAdmission.supplyOrder.symm f.snd).val := by
    change (NativeAdmission.supplyOrder.symm f.snd).val + 8 * f.fst.val = _
    ac_rfl
  have address : wb + NativePreparedAbsorbedCopy.ordinal (GroupStart) k < dest := by
    rw [orig]
    exact (Nat.add_lt_add_left (L.order f).isLt _).trans_le before
  have word : m (wb + NativePreparedAbsorbedCopy.ordinal (GroupStart) k) = (Compact).lengths i := by
    rw [hm _ (.inl address), orig, index]
    exact widthsAt f.fst f.snd
  exact absorbed_lookup m word (room.of_le (address.le.trans (Nat.le_add_right ..)))
    (room.of_le (by omega))

end NativePreparedGraphWidths
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedCopy
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedAbsorbedTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedCopy
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape
import CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape

/-!
# Generate the canonical absorbed source from the compact recursive choices

The native writer clears the real supply region, allocates its canonical
offsets and streams the four actual absorbed fields per motif into that
region. The retained holes are determined zero words, with no guessed bits.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedAbsorbedProjection

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM
open WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

private def zeroWord : Code .exact 2 := .op (.copy 1 1)

/-- Fill the full projection with literal zero before copying the selected fields. -/
def zeroCode : Code .exact 8 := OutputTape.loop zeroWord 0 1

/-- Public registers for the fixed zero initializer. -/
def zeroInitial (base extent : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  OutputTape.initial ![0, 0] 0 base extent mem

private theorem zero_exec {w base extent : ℕ} (mem : ℕ → ℕ) (fit : Fits w (base + extent)) :
    ∃ y, ExecWithin w zeroCode (zeroInitial base extent mem) y (9 * extent + 2) ∧
      y.mem = WordRAM.fill mem base extent 0 := by
  exact OutputTape.loop_fill_exec mem 0 fit

/-- The two native address banks and the fixed compact-copy pass. -/
def code : Code .exact 34 :=
  NativeOrdered.followedBy zeroCode
    (NativeOrdered.followedBy NativePreparedOffsets.code NativePreparedAbsorbedCopy.code)

/-- Public address banks for zeroing, allocation and the compact absorbed copy. -/
def initial (T : NativePreparedAbsorbedCopy.Tables) (motifs groupStart raw base extent : ℕ)
    (mem : ℕ → ℕ) : Data 34 :=
  let allocate := NativePreparedOffsets.initialAt T.widths T.pointers (motifs * 8) base mem
  let copy := NativePreparedAbsorbedCopy.initial T motifs groupStart raw mem
  NativeOrdered.banks (zeroInitial base extent mem) (NativeOrdered.banks allocate copy.regs).regs

/-- The shared real field's slice read characterizes a whole literal packed memory band. -/
theorem choiceTapeAt_of_fields {X : Type} {count base : ℕ} (L : FieldTape X count)
    (words : (q : X) → BitString (L.width q)) (mem : ℕ → ℕ)
    (read : ∀ (q : X) (b : Fin (L.width q)),
      mem (base + (L.slice q).start + b.val) = (words q b).toNat) :
    ChoiceTapeAt (L.pack words) base mem := by
  intro b
  have f := (finSigmaFinEquiv (n := L.lengths)).surjective b
  obtain ⟨⟨i, j⟩, hj⟩ := f
  have coord := congrArg Fin.val hj
  rw [finSigmaFinEquiv_apply, ← Packing.offset_id_eq_sum] at coord
  change (L.numberedSlice i).start + j.val = b.val at coord
  have index : (⟨(L.numberedSlice i).start + j.val,
      (Nat.add_lt_add_left j.isLt _).trans_le (L.numberedSlice i).endpoint⟩ : Fin L.extent) =
        b := Fin.ext coord
  have atField := congrFun (L.read_numberedSlice words i) j
  change L.pack words _ = _ at atField
  rw [index] at atField
  have h := read (L.order.symm i) j
  rw [L.slice_start, Equiv.apply_symm_apply] at h
  change mem (base + (L.numberedSlice i).start + j.val) = _ at h
  rw [Nat.add_assoc, coord] at h
  exact h.trans (congrArg Bool.toNat atField).symm

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Compact" => step.absorbedChoiceTape N term
local notation "Full" => step.supplyTape N term
/-- The original first column of the selected four-column absorption group. -/
def groupStart (layout : Bool) : ℕ := if layout then 0 else 4

local notation "GroupStart" => groupStart step.layout

/-- The actual original motif/supply key of a compact absorbed column. -/
def fullKey (q : Fin Motifs × Fin 4) : Fin Motifs × Supply :=
  (q.fst, NativeAdmission.supplyOrder (absorbedColumn step.layout q.snd))

private theorem fullKey_injective : Function.Injective (fullKey step) := by
  intro q u h
  have sameMotif : q.fst = u.fst := congrArg (Prod.fst : Fin Motifs × Supply → Fin Motifs) h
  refine Prod.ext sameMotif ((absorbedColumns step.layout).injective (Subtype.ext ?_))
  exact congrArg Prod.snd h

private theorem fullKey_group (q : Fin Motifs × Fin 4) :
    firstGroup (fullKey step q).snd = step.layout :=
  absorbedColumn_group step.layout q.snd

private theorem fullKey_cover (q : Fin Motifs × Supply) (h : firstGroup q.snd = step.layout) :
    ∃ a : Fin Motifs × Fin 4, fullKey step a = q := by
  let c := (absorbedColumns step.layout).symm ⟨q.snd, h⟩
  exact ⟨(q.fst, c), Prod.ext rfl
    (congrArg Subtype.val ((absorbedColumns step.layout).apply_symm_apply _))⟩

omit [Field K] in
private theorem ordinal_fullKey (q : Fin Motifs × Fin 4) :
    NativePreparedAbsorbedCopy.ordinal (GroupStart) ((Compact).order q).val =
      ((Full).order (fullKey step q)).val := by
  obtain ⟨m, c⟩ := q
  have C := c.isLt
  change NativePreparedAbsorbedCopy.ordinal (GroupStart) (c.val + 4 * m.val) =
    (NativeAdmission.supplyOrder.symm (NativeAdmission.supplyOrder
      (absorbedColumn step.layout c))).val + 8 * m.val
  unfold NativePreparedAbsorbedCopy.ordinal
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt C, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt C, Equiv.symm_apply_apply]
  cases step.layout <;> simp [absorbedColumn, groupStart] <;> omega

omit [Field K] in
/-- Generate the input image expected by the full gather from just the compact absorbed
choices. Only actual absorbed fields read the private input. -/
theorem exec {w raw base U : ℕ} (T : NativePreparedAbsorbedCopy.Tables)
    (hidden : step.LevelHiddenAssignment N term) (mem : ℕ → ℕ)
    (widthImage : ∀ (i : Fin Motifs) (e : Supply),
      mem (T.widths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e)
    (compact : ChoiceTapeAt (step.absorbedChoiceBits N term hidden) raw mem)
    (widthBefore : T.widths + Motifs * 8 ≤ T.pointers)
    (rawBefore : raw + (Compact).extent ≤ T.pointers)
    (before : T.pointers + Motifs * 8 ≤ base)
    (room : Fits w (base + (Full).extent)) (small : Fits w 8)
    (bound : ∀ m e, term.width m e ≤ U) :
    ∃ y, ExecWithin w code (initial T Motifs (GroupStart) raw base (Full).extent mem) y
      ((9 * (Full).extent + 2) + ((8 * (Motifs * 8) + 2) + ((Motifs * 4) * (7 * U + 18) + 2))) ∧
      step.AbsorbedInputImage N term hidden base y.mem ∧
      ∀ a, (a < T.pointers ∨ T.pointers + Motifs * 8 ≤ a) →
        (a < base ∨ base + (Full).extent ≤ a) → y.mem a = mem a := by
  have ptrBefore : T.pointers ≤ base := (Nat.le_add_right ..).trans before
  obtain ⟨z, zero, zeroed⟩ := zero_exec mem room
  have zFrame (a : ℕ) (h : a < base ∨ base + (Full).extent ≤ a) : z.mem a = mem a := by
    have outside : ¬(base ≤ a ∧ a < base + (Full).extent) := by omega
    rw [zeroed]
    exact WordRAM.fill_of_not_owns outside
  have widths' (i : Fin Motifs) (e : Supply) :
      z.mem (T.widths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e := by
    have col := (NativeAdmission.supplyOrder.symm e).isLt
    have row := i.isLt
    exact (zFrame _ (.inl (by omega))).trans (widthImage i e)
  obtain ⟨p, allocate, _, ptr, pFrame⟩ := step.supplyOffsets_exec N term z.mem widths'
    widthBefore (room.of_le (before.trans (Nat.le_add_right ..))) room
  have compact' : ChoiceTapeAt (step.absorbedChoiceBits N term hidden) raw p.mem :=
    compact.congr_before rawBefore fun a h =>
      (pFrame _ (.inl h)).trans (zFrame _ (.inl (h.trans_le ptrBefore)))
  let f (i : Fin (Motifs * 4)) := fullKey step ((Compact).order.symm i)
  let dest (i : Fin (Motifs * 4)) := base + ((Full).slice (f i)).start
  have length (i : Fin (Motifs * 4)) : (Compact).lengths i = (Full).width (f i) := rfl
  have original (i : Fin (Motifs * 4)) :
      NativePreparedAbsorbedCopy.ordinal (GroupStart) i.val = ((Full).order (f i)).val := by
    have eq := ordinal_fullKey step N term ((Compact).order.symm i)
    simpa only [Equiv.apply_symm_apply, f] using eq
  have origAt (q : Fin Motifs × Supply) :
      ((Full).order q).val = q.fst.val * 8 + (NativeAdmission.supplyOrder.symm q.snd).val := by
    change (NativeAdmission.supplyOrder.symm q.snd).val + 8 * q.fst.val = _
    ac_rfl
  have atWid (i : Fin (Motifs * 4)) :
      p.mem (T.widths + NativePreparedAbsorbedCopy.ordinal (GroupStart) i.val) =
        (Compact).lengths i := by
    rw [original, origAt]
    let q := f i
    have idx := ((Full).order q).isLt
    rw [origAt] at idx
    exact (pFrame _ (.inl ((Nat.add_lt_add_left idx _).trans_le widthBefore))).trans
      (widths' q.fst q.snd)
  have atDst (i : Fin (Motifs * 4)) :
      p.mem (T.pointers + NativePreparedAbsorbedCopy.ordinal (GroupStart) i.val) = dest i := by
    rw [original, origAt]
    let q := f i
    have pAt := ptr (step.motifAt q.fst) q.snd
    unfold supplyPointerAddress at pAt
    rw [Equiv.symm_apply_apply] at pAt
    exact pAt
  have disjoint : Function.Injective fun b : (i : Fin (Motifs * 4)) × Fin ((Compact).lengths i) =>
      dest b.fst + b.snd.val := by
    intro i j h
    let x : (a : Fin Motifs × Supply) × Fin ((Full).width a) := ⟨f i.fst, i.snd⟩
    let y : (a : Fin Motifs × Supply) × Fin ((Full).width a) := ⟨f j.fst, j.snd⟩
    have d : ((Full).slice x.fst).start + x.snd.val = ((Full).slice y.fst).start + y.snd.val :=
      Nat.add_left_cancel (by simpa only [dest, x, y, Nat.add_assoc] using h)
    have eq : x = y := slice_location_injective (Full) d
    have key := congrArg Sigma.fst eq
    have same : i.fst = j.fst := (Compact).order.symm.injective (fullKey_injective step key)
    have bit : i.snd.val = j.snd.val := congrArg (fun q => q.snd.val) eq
    apply Sigma.ext same
    obtain ⟨i, u⟩ := i
    obtain ⟨j, v⟩ := j
    change i = j at same
    subst j
    exact heq_of_eq (Fin.ext bit)
  have start (i : Fin (Motifs * 4)) : base ≤ dest i := Nat.le_add_right ..
  have endAt (i : Fin (Motifs * 4)) : dest i + (Compact).lengths i ≤ base + (Full).extent := by
    change base + ((Full).slice (f i)).start + (Compact).lengths i ≤ _
    rw [length, Nat.add_assoc]
    exact Nat.add_le_add_left ((Full).slice (f i)).endpoint _
  have widthsBound (i : Fin (Motifs * 4)) : (Compact).lengths i ≤ U :=
    bound (step.motifAt (f i).fst) (f i).snd
  have groupFit : (GroupStart) ≤ 4 := by unfold groupStart; split <;> decide
  have countFit : Fits w (Motifs * 4) := room.of_le (by omega)
  obtain ⟨y, scatter, read, timeline⟩ := NativePreparedAbsorbedCopy.exec T (Compact) p.mem dest
    groupFit (widthBefore.trans ptrBefore) before (rawBefore.trans ptrBefore) room
    (Nat.le_add_right ..) countFit small atWid atDst start endAt widthsBound disjoint
  let words (q : Fin Motifs × Supply) : BitString ((Full).width q) :=
    step.absorbedTapeWord N term hidden (step.motifAt q.fst) q.snd
  have all (q : Fin Motifs × Supply) (b : Fin ((Full).width q)) :
      y.mem (base + ((Full).slice q).start + b.val) = (words q b).toNat := by
    by_cases active : firstGroup q.snd = step.layout
    · obtain ⟨a, rfl⟩ := fullKey_cover step q active
      let i := (Compact).order a
      have fAt : f i = fullKey step a :=
        congrArg (fullKey step) ((Compact).order.symm_apply_apply a)
      have w : (Compact).lengths i = (Compact).width a := by
        unfold FieldTape.lengths
        rw [Equiv.symm_apply_apply]
      let bi := Fin.cast w.symm b
      have h := read i bi
      have addr : dest i = base + ((Full).slice (fullKey step a)).start := by
        unfold dest
        rw [fAt]
      rw [addr] at h
      have offset : ((Compact).numberedSlice i).start = ((Compact).slice a).start :=
        ((Compact).slice_start a).symm
      rw [offset] at h
      exact h.trans (ChoiceTapeAt.read (Compact) (step.absorbedChoiceWord N term hidden)
        compact' a b)
    · let addr := base + ((Full).slice q).start + b.val
      have inside : base ≤ addr ∧ addr < base + (Full).extent := by
        have h := ((Full).slice q).endpoint
        have bit := b.isLt
        dsimp only [addr]
        omega
      have noCopy (i : Fin (Motifs * 4)) :
          ¬(dest i ≤ addr ∧ addr < dest i + (Compact).lengths i) := by
        intro hit
        let j := addr - dest i
        have jlt : j < (Full).width (f i) := by
          have h := hit.2
          rw [length] at h
          dsimp only [j]
          omega
        let x : (k : Fin Motifs × Supply) × Fin ((Full).width k) := ⟨q, b⟩
        let y : (k : Fin Motifs × Supply) × Fin ((Full).width k) := ⟨f i, ⟨j, jlt⟩⟩
        have same : ((Full).slice x.fst).start + x.snd.val =
            ((Full).slice y.fst).start + y.snd.val := by
          have a : dest i + j = addr := Nat.add_sub_of_le hit.1
          apply Nat.add_left_cancel (n := base)
          simpa only [addr, dest, x, y, Nat.add_assoc] using a.symm
        have eq : x = y := slice_location_injective (Full) same
        exact active ((congrArg (fun q => firstGroup (Prod.snd (Sigma.fst q))) eq).trans
          (fullKey_group step _))
      have zeroAt : p.mem addr = 0 := by
        rw [pFrame _ (.inr (before.trans inside.1)), zeroed]
        exact WordRAM.fill_of_owns (base := base) (k := (Full).extent) inside
      rw [timeline addr noCopy, zeroAt]
      unfold words absorbedTapeWord
      rw [dite_eq_right active]
      rfl
  obtain ⟨a, wrote, sameMem⟩ := NativeOrdered.followedBy_exec allocate scatter
  obtain ⟨last, run, outputMem⟩ := NativeOrdered.followedBy_exec zero wrote
  have final : last.mem = y.mem := outputMem.trans sameMem
  have made := choiceTapeAt_of_fields (Full) words y.mem all
  refine ⟨last, run, final.symm ▸ made, ?_⟩
  intro a hp hs
  have noCopy (i : Fin (Motifs * 4)) : ¬(dest i ≤ a ∧ a < dest i + (Compact).lengths i) := by
    intro h
    exact hs.elim (fun b => (Nat.not_le_of_lt b) ((start i).trans h.1))
      (fun b => (Nat.not_lt_of_ge ((endAt i).trans b)) h.2)
  exact (congrFun final _).trans ((timeline _ noCopy).trans
    ((pFrame a hp).trans (zFrame a hs)))

end NativePreparedAbsorbedProjection
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOldHalf
public import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Enumerate the actual prepared old half-wire visits

The native cursor ranges across the sorted old owner fiber and both oriented
slots. Each iteration writes the canonical ordinal, raw hidden pointer and exact
width from the selected original graph.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedOldVisits

open WordRAM Geometry SixPartyLayout

private abbrev bank (i : Fin 19) : Fin 35 := Fin.castAdd 16 i
private abbrev cursor : Fin 35 := 19
private abbrev stop : Fin 35 := 20
private abbrev dest : Fin 35 := 21
private abbrev owners : Fin 35 := 22
private abbrev widths : Fin 35 := 23
private abbrev inverse : Fin 35 := 24
private abbrev owner : Fin 35 := 25
private abbrev ratio : Fin 35 := 26
private abbrev degree : Fin 35 := 27
private abbrev lanes : Fin 35 := 28
private abbrev childDegree : Fin 35 := 29
private abbrev hidden : Fin 35 := 30
private abbrev one : Fin 35 := 31
private abbrev zero : Fin 35 := 32
private abbrev ptr : Fin 35 := 33
private abbrev raw : Fin 35 := 34
private abbrev r0 : Fin 35 := bank 0
private abbrev r1 : Fin 35 := bank 1
private abbrev r2 : Fin 35 := bank 2
private abbrev r3 : Fin 35 := bank 3
private abbrev r4 : Fin 35 := bank 4
private abbrev r5 : Fin 35 := bank 5
private abbrev r6 : Fin 35 := bank 6
private abbrev r7 : Fin 35 := bank 7
private abbrev r8 : Fin 35 := bank 8
private abbrev r9 : Fin 35 := bank 9
private abbrev r10 : Fin 35 := bank 10
private abbrev r11 : Fin 35 := bank 11
private abbrev r12 : Fin 35 := bank 12
private abbrev r13 : Fin 35 := bank 13
private abbrev r14 : Fin 35 := bank 14
private abbrev r15 : Fin 35 := bank 15
private abbrev r16 : Fin 35 := bank 16
private abbrev r17 : Fin 35 := bank 17
private abbrev r18 : Fin 35 := bank 18

private def setup : Code .exact 35 := ram_exact[
  r0 ← owners; r1 ← widths; r2 ← inverse; r3 ← owner; r4 ← ratio; r5 ← degree;
  r6 ← lanes; r7 ← childDegree; r8 ← cursor; r9 ← one; r10 ← zero; r11 ← zero; r12 ← zero;
  r13 ← zero; r14 ← zero; r15 ← zero; r16 ← zero; r17 ← zero; r18 ← zero]

private abbrev slot : Fin 35 := bank NativePreparedOldHalf.halfWire
private abbrev record : Fin 35 := bank NativePreparedOldHalf.record
private abbrev width : Fin 35 := bank NativePreparedOldHalf.fieldWidth

private def save : Code .exact 35 := ram_exact[
  ptr ← hidden + slot; raw ← *ptr;
  *dest ← record; dest ← dest + one; *dest ← raw; dest ← dest + one;
  *dest ← width; dest ← dest + one; cursor ← cursor + one]

private def visit : Code .exact 35 :=
  .seq setup (.seq (NativePreparedOldHalf.code.rename bank) save)

/-- Fixed code for every original half-wire at one selected vertex. -/
def code : Code .exact 35 := .loop (.lt cursor stop) visit

/-- Start from the old graph tables and the selected vertex. -/
@[expose] def initial (T : NativePreparedOldHalf.Arrays)
    (site fan d h out rawBase visitBase : ℕ) (mem : ℕ → ℕ) : Data 35 :=
  ⟨Fin.append (fun _ : Fin 19 => 0)
    ![0, fan * (d + d), visitBase, T.owners, T.widths, T.inverse,
      site, fan, d, h, out, rawBase, 1, 0, 0, 0], mem⟩

private def Fixed (x : Data 35) (T : NativePreparedOldHalf.Arrays)
    (site fan d h out rawBase : ℕ) : Prop :=
  x.regs stop = fan * (d + d) ∧
  x.regs owners = T.owners ∧ x.regs widths = T.widths ∧ x.regs inverse = T.inverse ∧
  x.regs owner = site ∧ x.regs ratio = fan ∧ x.regs degree = d ∧ x.regs lanes = h ∧
  x.regs childDegree = out ∧ x.regs hidden = rawBase ∧ x.regs one = 1 ∧ x.regs zero = 0

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) {K : Type} (N : A.Network K)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Sites" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "Fan" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
local notation "Rows" => Fan * (D + D)

/-- The actual old half-wire index associated to one fiber row and oriented slot. -/
def rawHalfIndex (v : Fin Sites) (i : Fin Fan) (s : Fin D ⊕ Fin D) : ℕ :=
  (positionNumber n (shrinkBits j r) (step.sourceNumber v i).val).val * (D + D) +
    (finSumFinEquiv s).val

/-- The index lies in the original global oriented half-wire bank. -/
theorem rawHalfIndex_lt (v : Fin Sites) (i : Fin Fan) (s : Fin D ⊕ Fin D) :
    rawHalfIndex step v i s < n * H * (D + D) := by
  let p := positionNumber n (shrinkBits j r) (step.sourceNumber v i).val
  change p.val * (D + D) + (finSumFinEquiv s).val < _
  rw [Nat.mul_comm p.val, Nat.add_comm]
  exact (finProdFinEquiv (p, finSumFinEquiv s)).isLt

private theorem visit_exec {w rawBase dst : ℕ} (T : NativePreparedOldHalf.Arrays)
    (v : Fin Sites) (i : Fin Fan) (s : Fin D ⊕ Fin D) (x : Data 35)
    (pub : Fixed x T v.val Fan D H out rawBase)
    (atCursor : x.regs cursor = i.val * (D + D) + (finSumFinEquiv s).val)
    (atDest : x.regs dest = dst)
    (ownerAt : x.mem (T.owners + 2 * (v.val * Fan + i.val) + 1) =
      (positionNumber _ _ (step.sourceNumber v i).val).val)
    (oldWidths : ∀ e, x.mem (T.widths + (arcNumber _ _ _ e).val) = N.width e)
    (oldInverse : ∀ e : Arc n D (shrinkBits j r), x.mem (T.inverse + (arcNumber _ _ _ e).val) =
      (arcNumber _ _ _ (A.route.symm e)).val)
    (room : NativePreparedOldHalf.Room w T (n * H) Sites Fan D H out)
    (rawFit : Fits w (rawBase + n * H * (D + D))) (outFit : Fits w (dst + 3))
    (nextFit : Fits w (i.val * (D + D) + (finSumFinEquiv s).val + 1)) :
    let q := i.val * (D + D) + (finSumFinEquiv s).val
    let source := x.mem (rawBase + rawHalfIndex step v i s)
    let width := N.width (A.halfArc (step.sourceNumber v i).val s)
    ∃ y, ExecWithin w visit x y 54 ∧ Fixed y T v.val Fan D H out rawBase ∧
      y.regs cursor = q + 1 ∧ y.regs dest = dst + 3 ∧
      y.mem = writeWords x.mem dst ![out + out + q, source, width] := by
  intro q source length
  obtain ⟨stopAt, ownersAt, widthsAt, inverseAt, ownerAt', ratioAt, degreeAt, lanesAt, childAt,
    hiddenAt, oneAt, zeroAt⟩ := pub
  let init := NativePreparedOldHalf.initial T v.val Fan D H out q x.mem
  obtain ⟨z, pre, view⟩ : ∃ z, ExecWithin w setup x z 19 ∧ z.comap bank = init := by
    wram_exec [setup, ownersAt, widthsAt, inverseAt, ownerAt', ratioAt, degreeAt, lanesAt,
      childAt, atCursor, oneAt, zeroAt]
    apply Data.ext
    · funext k
      fin_cases k <;> rfl
    · rfl
  obtain ⟨p, run, rank, slotAt, _, widthAt, unchanged⟩ := NativePreparedOldHalf.exec step N T
    x.mem v i s ownerAt oldWidths oldInverse room
  have inject : Function.Injective bank := Fin.castAdd_injective 19 16
  let b := p.extend bank z
  have query : ExecWithin w (NativePreparedOldHalf.code.rename bank) z b 26 := by
    change ExecWithin w NativePreparedOldHalf.code init p 26 at run
    exact (view.symm ▸ run).rename inject
  have after : b.comap bank = p := Data.comap_extend inject p z
  have bMem : b.mem = x.mem := (congrArg Data.mem after).trans unchanged
  have bSlot : b.regs slot = rawHalfIndex step v i s :=
    (congrFun (congrArg Data.regs after) _).trans slotAt
  have bRecord : b.regs record = out + out + q :=
    (congrFun (congrArg Data.regs after) _).trans rank
  have bWidth : b.regs width = length :=
    (congrFun (congrArg Data.regs after) _).trans widthAt
  have preserved (k : Fin 35) (hk : 19 ≤ k.val) : b.regs k = x.regs k :=
    (Data.extend_regs_of_forall_ne p z k (fun j eq => by
      have same : j.val = k.val := congrArg Fin.val eq
      have bound := j.isLt
      omega)).trans (pre.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun j => 19 ≤ j.val) (by decide) k hk))
  have bDest : b.regs dest = dst := (preserved dest (by decide)).trans atDest
  have bCursor : b.regs cursor = q := (preserved cursor (by decide)).trans atCursor
  have bHidden : b.regs hidden = rawBase := (preserved hidden (by decide)).trans hiddenAt
  have bOne : b.regs one = 1 := (preserved one (by decide)).trans oneAt
  have bPointer : Fits w (rawBase + rawHalfIndex step v i s) :=
    rawFit.of_le (Nat.add_le_add_left (rawHalfIndex_lt step v i s).le _)
  have next1 := outFit.of_le (show dst + 1 ≤ dst + 3 by omega)
  have next2 := outFit.of_le (show dst + 2 ≤ dst + 3 by omega)
  obtain ⟨y, emit, cur, rows, cells⟩ : ∃ y, ExecWithin w save b y 9 ∧
      y.regs cursor = q + 1 ∧ y.regs dest = dst + 3 ∧
      y.mem = writeWords x.mem dst ![out + out + q, source, length] := by
    wram_exec [save, bDest, bCursor, bHidden, bOne, bSlot, bRecord, bWidth,
      bPointer, bMem, outFit, next1, next2, nextFit, Nat.add_assoc]
    refine ⟨rfl, rfl, ?_⟩
    rw [Nat.add_assoc out out q]
    change writeWords b.mem dst ![out + (out + q), source, length] = _
    rw [bMem]
  have stable (k : Fin 35) (hk : k.val = 20 ∨ 22 ≤ k.val ∧ k.val ≤ 32) :
      y.regs k = x.regs k :=
    (emit.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun j => j.val = 20 ∨ 22 ≤ j.val ∧ j.val ≤ 32) (by decide) k hk)).trans
      (preserved k (by omega))
  refine ⟨y, pre.seq (query.seq emit), ?_, cur, rows, cells⟩
  exact ⟨(stable stop (by decide)).trans stopAt, (stable owners (by decide)).trans ownersAt,
    (stable widths (by decide)).trans widthsAt, (stable inverse (by decide)).trans inverseAt,
    (stable owner (by decide)).trans ownerAt', (stable ratio (by decide)).trans ratioAt,
    (stable degree (by decide)).trans degreeAt, (stable lanes (by decide)).trans lanesAt,
    (stable childDegree (by decide)).trans childAt, (stable hidden (by decide)).trans hiddenAt,
    (stable one (by decide)).trans oneAt, (stable zero (by decide)).trans zeroAt⟩

/-- Numerical order within the old bank, before adding the child-port prefix. -/
def bankIndex : (Fin Fan × (Fin D ⊕ Fin D)) ≃ Fin Rows :=
  ((Equiv.refl (Fin Fan)).prodCongr finSumFinEquiv).trans finProdFinEquiv

/-- The numerical record position agrees with the actual sorted fiber and oriented slot. -/
theorem bankIndex_val (i : Fin Fan) (s : Fin D ⊕ Fin D) :
    (bankIndex (j := j) (i, s)).val = i.val * (D + D) + (finSumFinEquiv s).val := by
  change (finSumFinEquiv s).val + (D + D) * i.val = _
  ac_rfl

/-- The three literal visit columns for the actual old record at this bank position. -/
def words (v : Fin Sites) (rawBase : ℕ) (mem : ℕ → ℕ) (q : Fin Rows) : Fin 3 → ℕ :=
  let chosen := (bankIndex (j := j)).symm q
  let u := (step.sourceNumber v chosen.fst).val
  ![out + out + q.val, mem (rawBase + rawHalfIndex step v chosen.fst chosen.snd),
    N.width (A.halfArc u chosen.snd)]

/-- The first column is the typed prepared ordinal, for every original half-wire. -/
theorem words_ordinal {maps : ℕ} (v : Fin Sites) (rawBase : ℕ) (mem : ℕ → ℕ)
    (partyOrder : step.PartyRecordsAt ((positionNumber _ _).symm v) ≃ Fin maps)
    (i : Fin Fan) (s : Fin D ⊕ Fin D) :
    words step N v rawBase mem (bankIndex (j := j) (i, s)) 0 =
      (step.preparedRecordOrder v partyOrder
        (step.halfKey _ (step.sourceNumber v i) s)).val := by
  change out + out + (bankIndex (j := j) (i, s)).val = _
  rw [bankIndex_val, step.preparedRecordOrder_half]

/-- Emit the complete old half-wire visit bank in its actual typed order. -/
theorem exec {w rawBase visitBase : ℕ} (T : NativePreparedOldHalf.Arrays)
    (v : Fin Sites) (mem : ℕ → ℕ)
    (ownerAt : ∀ i : Fin Fan, mem (T.owners + 2 * (v.val * Fan + i.val) + 1) =
      (positionNumber _ _ (step.sourceNumber v i).val).val)
    (oldWidths : ∀ e, mem (T.widths + (arcNumber _ _ _ e).val) = N.width e)
    (oldInverse : ∀ e : Arc n D (shrinkBits j r), mem (T.inverse + (arcNumber _ _ _ e).val) =
      (arcNumber _ _ _ (A.route.symm e)).val)
    (lookupRoom : NativePreparedOldHalf.Room w T (n * H) Sites Fan D H out)
    (ownersBefore : T.owners + 2 * (Sites * Fan) ≤ visitBase)
    (widthsBefore : T.widths + n * D * H ≤ visitBase)
    (inverseBefore : T.inverse + n * D * H ≤ visitBase)
    (rawBefore : rawBase + n * H * (D + D) ≤ visitBase)
    (room : Fits w (visitBase + 3 * Rows)) :
    ∃ y, ExecWithin w code (initial T v.val Fan D H out rawBase visitBase mem) y
        (56 * Rows + 2) ∧
      (∀ (i : Fin Rows) (k : Fin 3),
        y.mem (visitBase + 3 * i.val + k.val) = words step N v rawBase mem i k) ∧
      ∀ a, a < visitBase ∨ visitBase + 3 * Rows ≤ a → y.mem a = mem a := by
  let x := initial T v.val Fan D H out rawBase visitBase mem
  let state (z : Data 35) := Fixed z T v.val Fan D H out rawBase ∧
    z.regs dest = visitBase + 3 * z.regs cursor
  refine ExecWithin.loop_writeWords (ticks := 54) visit cursor stop x visitBase mem
    (words step N v rawBase mem) state
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ rfl rfl
    (fun _ ok => ok.1.1) ?_
  intro z ok frame go
  obtain ⟨fixed, atDest⟩ := ok
  let q : Fin Rows := ⟨z.regs cursor, go⟩
  let pair := (bankIndex (j := j)).symm q
  let i := pair.fst
  let s := pair.snd
  let dst := visitBase + 3 * q.val
  have qLt := q.isLt
  have back : bankIndex (j := j) (i, s) = q := (bankIndex (j := j)).apply_symm_apply q
  have index : i.val * (D + D) + (finSumFinEquiv s).val = q.val := by
    rw [← bankIndex_val, back]
  have atCursor : z.regs cursor = i.val * (D + D) + (finSumFinEquiv s).val := index.symm
  have siteRow : v.val * Fan + i.val < Sites * Fan := by
    rw [Nat.mul_comm v.val, Nat.add_comm]
    exact (finProdFinEquiv (v, i)).isLt
  have ownerRead : z.mem (T.owners + 2 * (v.val * Fan + i.val) + 1) =
      (positionNumber _ _ (step.sourceNumber v i).val).val :=
    (frame _ (Or.inl (by omega))).trans (ownerAt i)
  have widthsRead (e : Arc n D (shrinkBits j r)) :
      z.mem (T.widths + (arcNumber _ _ _ e).val) = N.width e := by
    have len := (arcNumber _ _ _ e).isLt
    exact (frame _ (Or.inl (by omega))).trans (oldWidths e)
  have inverseRead (e : Arc n D (shrinkBits j r)) :
      z.mem (T.inverse + (arcNumber _ _ _ e).val) =
        (arcNumber _ _ _ (A.route.symm e)).val := by
    have len := (arcNumber _ _ _ e).isLt
    exact (frame _ (Or.inl (by omega))).trans (oldInverse e)
  have rawRead : z.mem (rawBase + rawHalfIndex step v i s) =
      mem (rawBase + rawHalfIndex step v i s) :=
    frame _ (Or.inl ((Nat.add_lt_add_left (rawHalfIndex_lt step v i s) _).trans_le rawBefore))
  obtain ⟨y, run, fixed', cur, dest', cells⟩ := visit_exec step N T v i s z fixed atCursor
    atDest ownerRead widthsRead inverseRead lookupRoom (room.of_le (rawBefore.trans (by omega)))
    (room.of_le (by omega)) (room.of_le (by rw [index]; omega))
  rw [index] at cur cells
  refine ⟨y, run, ⟨fixed', ?_⟩, cur, ?_⟩
  · rw [dest', cur]
    omega
  · rw [cells, rawRead]
    rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedOldVisits

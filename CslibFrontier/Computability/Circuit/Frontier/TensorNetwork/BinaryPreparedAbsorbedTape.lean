/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape
import all CslibFrontier.Computability.WordRAM.Copy

/-!
# The private absorbed supply projection of the recursive assignment

A private word is selected at the actual owner of its motif's absorbed role.
The projection lays all private words out in canonical supply order. The
retained intervals in this source projection are unused and filled with zero.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Vertex" => Fin Nodes × BitString r
local notation "tape" => step.supplyTape N term
local notation "owner" => step.outputNumbering.nodes

/-- The selected private choices at every numbered child vertex. -/
abbrev LevelHiddenAssignment := (v : Vertex) → step.PreparedHidden N term v

/-- In a private supply word, the recursive assignment is queried at the actual
numbered owner of the source party's absorbed site. -/
def absorbedTapeWord (hidden : step.LevelHiddenAssignment N term)
    (m : step.geometry.Motif) (e : Supply) :
    BitString (term.width m e) :=
  if he : firstGroup e = step.layout then
    let role := SixPartyLayout.site step.layout (supplySrc e)
    let u := step.geometry.roleSite step.layout m role
    let a : step.geometry.LocalSite step.layout ((owner).symm ((owner) u)) :=
      ⟨(m, role), ((owner).symm_apply_apply u).symm⟩
    (hidden ((owner) u)).snd a ⟨e, he, rfl⟩
  else fun _ => false

omit [Field K] in
/-- Every selected site reads exactly its own hidden private word. -/
theorem absorbedTapeWord_owner (hidden : step.LevelHiddenAssignment N term) (v : Vertex)
    (a : step.geometry.LocalSite step.layout ((owner).symm v))
    (e : Private step.layout (Prod.snd (Subtype.val a))) :
    step.absorbedTapeWord N term hidden (Prod.fst (Subtype.val a)) e.val =
      (hidden v).snd a e := by
  obtain ⟨⟨m, role⟩, atOwner⟩ := a
  obtain ⟨e, he, hr⟩ := e
  change SixPartyLayout.site step.layout (supplySrc e) = role at hr
  subst role
  unfold absorbedTapeWord
  rw [dite_eq_left he]
  have atV := congrArg (owner) atOwner
  rw [Equiv.apply_symm_apply] at atV
  subst v
  rfl

/-- Pack the projection of all actual hidden words in the canonical supply order. -/
def absorbedInput (hidden : step.LevelHiddenAssignment N term) : BitString (tape).extent :=
  (tape).pack fun q => step.absorbedTapeWord N term hidden (step.motifAt q.fst) q.snd

/-- The physical input image of the projected recursive assignment. -/
def AbsorbedInputImage (hidden : step.LevelHiddenAssignment N term)
    (raw : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ b : Fin (tape).extent, mem (raw + b.val) = (step.absorbedInput N term hidden b).toNat

omit [Field K] in
/-- Reading the canonical interval in the projected hidden tape returns the selected private bit. -/
theorem absorbedInput_read (hidden : step.LevelHiddenAssignment N term) (v : Vertex)
    (a : step.geometry.LocalSite step.layout ((owner).symm v))
    (e : Private step.layout (Prod.snd (Subtype.val a)))
    (b : Fin (term.width (Prod.fst (Subtype.val a)) e.val)) :
    let m := Prod.fst (Subtype.val a)
    let off := NativePreparedPartyBanks.supplyAddress step N term 0 m e.val
    let loc : Fin (tape).extent := ⟨off + b.val, (Nat.add_lt_add_left b.isLt _).trans_le
      (Nat.zero_add (tape).extent ▸
        NativePreparedPartyBanks.supplyAddress_end step N term 0 m e.val)⟩
    step.absorbedInput N term hidden loc = (hidden v).snd a e b := by
  intro m off loc
  let key := (step.motifAt.symm m, e.val)
  let f (k : Fin Motifs × Supply) : BitString ((tape).width k) :=
    step.absorbedTapeWord N term hidden (step.motifAt k.fst) k.snd
  have count : (tape).width key = term.width m e.val := by
    change term.width (step.motifAt (step.motifAt.symm m)) e.val = _
    rw [Equiv.apply_symm_apply]
  let i := Fin.cast count.symm b
  have atBit := congrFun ((tape).read_slice f key) i
  have locEq : (⟨((tape).slice key).start + i.val,
      (Nat.add_lt_add_left i.isLt _).trans_le ((tape).slice key).endpoint⟩ :
      Fin (tape).extent) = loc := by
    apply Fin.ext
    change ((tape).slice key).start + b.val = 0 + ((tape).slice key).start + b.val
    rw [Nat.zero_add]
  change step.absorbedInput N term hidden _ = f key i at atBit
  rw [locEq] at atBit
  refine atBit.trans ?_
  refine Eq.trans ?_ (congrFun (step.absorbedTapeWord_owner N term hidden v a e) b)
  suffices ∀ u (h : m = u), step.absorbedTapeWord N term hidden u e.val
      (Fin.cast (congrArg (fun t => term.width t e.val) h) b) =
        step.absorbedTapeWord N term hidden m e.val b from
    this _ (step.motifAt.apply_symm_apply m).symm
  rintro _ rfl
  rfl

omit [Field K] in
/-- Copy the actual private projection to the canonical supply region on the same memory.
A later retained scatter fills the shared intervals. -/
theorem absorbedPayload_exec {w raw base : ℕ} (hidden : step.LevelHiddenAssignment N term)
    (mem : ℕ → ℕ)
    (image : step.AbsorbedInputImage N term hidden raw mem)
    (before : raw + (tape).extent ≤ base) (one : Fits w 1)
    (fit : Fits w (base + (tape).extent)) :
    ∃ y, ExecWithin w ArrayCopy.exactProgram ⟨![raw, base, (tape).extent, 0, 0, 0, 0], mem⟩ y
      (7 * (tape).extent + 4) ∧
      (∀ v : Fin (Nodes * 2 ^ r),
        NativePreparedPartyBanks.AbsorbedPayload step N term v
          (hidden ((positionNumber Nodes r).symm v)) base y.mem) ∧
      ∀ a, a < base ∨ base + (tape).extent ≤ a → y.mem a = mem a := by
  let x : Data 7 := ⟨![raw, base, (tape).extent, 0, 0, 0, 0], mem⟩
  have sourceFit := fit.of_le (before.trans (Nat.le_add_right ..))
  obtain ⟨y, run, copied, _⟩ := ArrayCopy.exec_exact_with_registers x one sourceFit fit
    (Or.inl before)
  change y.mem = ArrayCopy.copyPrefix mem raw base (tape).extent at copied
  refine ⟨y, run, ?_, fun a h => ?_⟩
  · intro v a e b
    let m := Prod.fst (Subtype.val a)
    let off := NativePreparedPartyBanks.supplyAddress step N term 0 m e.val
    have lt : off + b.val < (tape).extent := (Nat.add_lt_add_left b.isLt _).trans_le
      (Nat.zero_add (tape).extent ▸
        NativePreparedPartyBanks.supplyAddress_end step N term 0 m e.val)
    have loc : NativePreparedPartyBanks.supplyAddress step N term base m e.val + b.val =
        base + (off + b.val) := by
      unfold off NativePreparedPartyBanks.supplyAddress
      rw [Nat.zero_add, Nat.add_assoc]
    change y.mem (NativePreparedPartyBanks.supplyAddress step N term base m e.val + b.val) = _
    rw [loc, copied, ArrayCopy.copyPrefix_read lt]
    exact (image ⟨_, lt⟩).trans (congrArg Bool.toNat
      (step.absorbedInput_read N term hidden ((positionNumber Nodes r).symm v) a e b))
  · rw [copied, ArrayCopy.copyPrefix_outside (by omega)]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

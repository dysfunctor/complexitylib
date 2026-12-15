/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import CslibFrontier.Computability.WordRAM.ScratchInput

/-!
# Fixed ROM of the actual party record columns

The selected public layout chooses the 32 finite rows. Their literal roles,
parties, record kinds and supply indices occupy four consecutive words each.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PartyRecordOrder.NativeRom

open WordRAM SixPartyLayout
open RefreshNumbering.NativePortTables

/-- Install the constant party-column table for this layout at the supplied base. -/
def code (first : Bool) : Code .exact 3 :=
  putWords (tableWords (rows := 2 ^ 5) (words first))

/-- The table destination is the sole caller-supplied register parameter. -/
def initial (base : ℕ) (mem : ℕ → ℕ) : Data 3 := writerInput base mem

/-- Every local column is stored exactly in role, party, kind and supply order. -/
def Stored (first : Bool) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (c : Fin 32) (f : Fin 4), mem (base + (c.val * 4 + f.val)) = words first c f

private theorem cell_lt (c : Fin 32) (f : Fin 4) : c.val * 4 + f.val < 128 := by
  simpa only [Nat.mul_comm 4] using Nat.mul_add_lt_mul_of_lt_of_lt c.isLt f.isLt

/-- The installed role table survives any update beyond its last cell. -/
theorem Stored.congr_prefix {first : Bool} {base limit : ℕ} {mem next : ℕ → ℕ}
    (stored : Stored first base mem) (before : base + 128 ≤ limit)
    (frame : ∀ a < limit, next a = mem a) : Stored first base next :=
  fun c f => (frame _ ((Nat.add_lt_add_left (cell_lt c f) base).trans_le before)).trans
    (stored c f)

private theorem words_lt (first : Bool) (i : Fin 32) (f : Fin 4) : words first i f < 8 := by
  unfold words
  let a := column first i
  change (let ⟨p, k⟩ := a
    (![PlacementTable.NativeRoleAddress.roleWord (SixPartyLayout.site first p),
      (NativeScalar.partyOrder.symm p).val, kind k, supply k] : Fin 4 → ℕ) f) < 8
  obtain ⟨p, k⟩ := a
  fin_cases f
  · change PlacementTable.NativeRoleAddress.roleWord (SixPartyLayout.site first p) < 8
    cases SixPartyLayout.site first p <;> decide
  · exact (NativeScalar.partyOrder.symm p).isLt.trans (by decide)
  · change kind k < 8
    rcases k with k | k | e | e <;> simp [kind]
  · rcases k with k | k | e | e
    · exact (by decide : 0 < 8)
    · exact (by decide : 0 < 8)
    · exact (NativeAdmission.supplyOrder.symm e.val).isLt
    · exact (NativeAdmission.supplyOrder.symm e.val).isLt

/-- One constant installation costs 385 ticks in either layout and frames all other cells. -/
theorem exec {w : ℕ} (first : Bool) (base : ℕ) (mem : ℕ → ℕ)
    (room : Fits w (base + 128)) :
    ∃ y, ExecWithin w (code first) (initial base mem) y 385 ∧ Stored first base y.mem ∧
      ∀ a, a < base ∨ base + 128 ≤ a → y.mem a = mem a := by
  let rows := tableWords (rows := 2 ^ 5) (words first)
  have len : rows.length = 128 := tableWords_length _
  have cellFit : ∀ c ∈ rows, Fits w c :=
    tableWords_fits (rows := 2 ^ 5) _ (fun i f => room.of_le (by have := words_lt first i f; omega))
  have fits : Fits w (base + rows.length) := len.symm ▸ room
  obtain ⟨y, run, image⟩ := putWords_exec rows (writerInput base mem) rfl fits cellFit
  have timeEq : 3 * rows.length + 1 = 385 := by rw [len]
  refine ⟨y, timeEq ▸ run, ?_, ?_⟩
  · intro c f
    have below : c.val * 4 + f.val < rows.length := (cell_lt c f).trans_eq len.symm
    rw [image]
    change ScratchInput.installPrefix mem (rows.getD · 0) base rows.length
      (base + (c.val * 4 + f.val)) = _
    rw [ScratchInput.installPrefix_read below]
    exact tableWords_at (rows := 2 ^ 5) _ c f
  · intro a h
    rw [image]
    apply ScratchInput.installPrefix_outside
    change a < base ∨ base + rows.length ≤ a
    simpa only [len] using h

private abbrev writer : Fin 3 → Fin 4 := Fin.castAdd 1

/-- Select either literal table using the runtime layout word. -/
def dispatch : Code .exact 4 :=
  .branch (.eq 3 1) ((code false).rename writer) ((code true).rename writer)

/-- The verified selected layout word accompanies the base. -/
@[expose] def dispatchInitial (first : Bool) (base : ℕ) (mem : ℕ → ℕ) : Data 4 :=
  ⟨![base, 0, 1, first.toNat], mem⟩

/-- A single fixed dispatcher installs the appropriate ROM within 387 ticks. -/
theorem dispatch_exec {w : ℕ} (first : Bool) (base : ℕ) (mem : ℕ → ℕ)
    (room : Fits w (base + 128)) :
    ∃ y, ExecWithin w dispatch (dispatchInitial first base mem) y 387 ∧
      Stored first base y.mem ∧ ∀ a, a < base ∨ base + 128 ≤ a → y.mem a = mem a := by
  let x := dispatchInitial first base mem
  have begin : x.comap writer = initial base mem := by
    refine Data.ext ?_ ?_
    · funext i
      fin_cases i <;> rfl
    · rfl
  obtain ⟨z, inst, stored, frame⟩ := exec first base mem room
  let y := z.extend writer x
  have h : ExecWithin w ((code first).rename writer) x y 385 :=
    (begin.symm ▸ inst).rename (Fin.castAdd_injective 3 1)
  refine ⟨y, ?_, stored, frame⟩
  cases first with
  | false =>
    have cond : (Cond.eq (3 : Fin 4) 1).Holds x := rfl
    exact (ExecWithin.branch_pos (neg := (code true).rename writer) cond h).mono (by decide)
  | true =>
    have cond : ¬ (Cond.eq (3 : Fin 4) 1).Holds x := by
      change ¬ (1 : ℕ) = 0
      decide
    exact ExecWithin.branch_neg (pos := (code false).rename writer) cond h

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PartyRecordOrder.NativeRom

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRom
public import CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRom
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Route actual supply pointers to all their party records

Each motif has eight physical supply slots. The fixed party ROM identifies
incident supply and absorbed argument records and their slot number. Both
incident arguments and the absorbed source may share the same raw word.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedSupplyPointers

open WordRAM Geometry SixPartyLayout PlacementTable
open WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

private abbrev index : Fin 16 := 0
private abbrev rom : Fin 16 := 1
private abbrev bank : Fin 16 := 2
private abbrev partyRaw : Fin 16 := 3
private abbrev one : Fin 16 := 4
private abbrev two : Fin 16 := 5
private abbrev four : Fin 16 := 6
private abbrev eight : Fin 16 := 7
private abbrev cols : Fin 16 := 8
private abbrev motif : Fin 16 := 9
private abbrev column : Fin 16 := 10
private abbrev row : Fin 16 := 11
private abbrev tag : Fin 16 := 12
private abbrev supply : Fin 16 := 13
private abbrev ptr : Fin 16 := 14
private abbrev answer : Fin 16 := 15

private def role : Code .exact 16 := ram_exact[
  column ← index % cols; ptr ← column * four; ptr ← rom + ptr; ptr ← ptr + two; tag ← *ptr]

private def keep : Code .exact 16 := ram_exact[ptr ← partyRaw + index; answer ← *ptr]

private def lookup : Code .exact 16 := ram_exact[
  ptr ← ptr + one; supply ← *ptr; motif ← index / cols; row ← motif * eight; row ← row + supply;
  ptr ← bank + row; answer ← *ptr]

private def scalar : Code .exact 16 := .seq role (.branch (.lt tag two) keep lookup)

private def params (roleBase supplyBase rawBase i : ℕ) : Fin 16 → ℕ :=
  ![i, roleBase, supplyBase, rawBase, 1, 2, 4, 8, 32, 0, 0, 0, 0, 0, 0, 0]

/-- A fixed loop producing all supply pointers in the party raw buffer in place. -/
def code : Code .exact 36 := OutputTape.loop scalar index answer

/-- Only the actual three table addresses and the physical motif count initialize the scan. -/
def initial (roleBase supplyBase rawBase motifs : ℕ) (mem : ℕ → ℕ) : Data 36 :=
  OutputTape.initial (params roleBase supplyBase rawBase 0) index rawBase (motifs * 32) mem

/-- The update condition read by the native scan, using the actual fixed party ROM. -/
def usesSupply (layout : Bool) (c : Fin 32) : Prop := 2 ≤ PartyRecordOrder.words layout c 2

/-- The canonical supply pointer selected by the actual physical field number. -/
def pointer (layout : Bool) (supplyBase : ℕ) (mem : ℕ → ℕ) (i : ℕ) (c : Fin 32) : ℕ :=
  mem (supplyBase + (i * 8 + PartyRecordOrder.words layout c 3))

private def value (layout : Bool) (supplyBase rawBase : ℕ) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  let c : Fin 32 := ⟨i % 32, Nat.mod_lt _ (by decide)⟩
  if 2 ≤ PartyRecordOrder.words layout c 2 then pointer layout supplyBase mem (i / 32) c
  else mem (rawBase + i)

private theorem scalar_exec {w romBase supplyBase rawBase motifs : ℕ} (layout : Bool)
    (i : Fin (motifs * 32)) (mem : ℕ → ℕ)
    (stored : PartyRecordOrder.NativeRom.Stored layout romBase mem)
    (romEnd : romBase + 128 ≤ rawBase) (supplyEnd : supplyBase + motifs * 8 ≤ rawBase)
    (fit : Fits w (rawBase + motifs * 32)) :
    ∃ y, ExecWithin w scalar
        ⟨Function.update (params romBase supplyBase rawBase 0) index i.val, mem⟩ y 14 ∧
      y.mem = mem ∧ y.regs answer = value layout supplyBase rawBase mem i.val := by
  let c : Fin 32 := ⟨i.val % 32, Nat.mod_lt _ (by decide)⟩
  let m : Fin motifs := ⟨i.val / 32, (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).2 i.isLt⟩
  let t := PartyRecordOrder.words layout c 2
  let e := PartyRecordOrder.words layout c 3
  let cr := romBase + c.val * 4
  have mLt := m.isLt
  have cLt := c.isLt
  have eLt : e < 8 := PartyRecordOrder.NativeRom.words_lt layout c 3
  have fitCol : Fits w c.val := fit.of_le (by omega)
  have fitCol4 : Fits w (c.val * 4) := fit.of_le (by omega)
  have fitCr : Fits w cr := fit.of_le (by unfold cr; omega)
  have tagAddr : Fits w (cr + 2) := fit.of_le (by unfold cr; omega)
  have edgeAddr : Fits w (cr + 2 + 1) := fit.of_le (by unfold cr; omega)
  have rowFit : Fits w (m.val * 8 + e) := fit.of_le (by omega)
  have firstFit : Fits w (m.val * 8) := rowFit.of_le (Nat.le_add_right ..)
  have mFit : Fits w m.val := firstFit.of_le (Nat.le_mul_of_pos_right _ (by decide))
  have pickFit : Fits w (supplyBase + (m.val * 8 + e)) := fit.of_le (by omega)
  have keepFit : Fits w (rawBase + i.val) := fit.of_le (Nat.add_le_add_left i.isLt.le _)
  have tagAt : mem (cr + 2) = t := stored c 2
  have supplyAt : mem (cr + 2 + 1) = e := by
    simpa only [cr, Nat.add_assoc, show (3 : Fin 4).val = 3 from rfl] using stored c 3
  change ∃ y, ExecWithin w scalar _ y 14 ∧ y.mem = mem ∧ y.regs answer =
    if 2 ≤ t then pointer layout supplyBase mem m.val c else mem (rawBase + i.val)
  apply WP.exists_execWithin
  by_cases h : t < 2 <;>
    wram_exec [scalar, role, keep, lookup, params, Matrix.cons_val, index, cols, rom, bank,
      partyRaw, one, two, four, eight, Function.update_self, Function.update_of_ne,
      fitCol, fitCol4, fitCr, tagAddr, tagAt, edgeAddr, supplyAt, keepFit, mFit, firstFit,
      rowFit, pickFit, m, c, cr, h]
  · exact ⟨rfl, (ite_eq_right (Nat.not_le_of_gt h)).symm⟩
  · exact ⟨rfl, (ite_eq_left (Nat.le_of_not_gt h)).symm⟩

/-- Install all incident and absorbed supply pointers, preserving every other memory cell. -/
theorem exec {w romBase supplyBase rawBase motifs : ℕ} (layout : Bool) (mem : ℕ → ℕ)
    (stored : PartyRecordOrder.NativeRom.Stored layout romBase mem)
    (romEnd : romBase + 128 ≤ rawBase) (supplyEnd : supplyBase + motifs * 8 ≤ rawBase)
    (fit : Fits w (rawBase + motifs * 32)) :
    ∃ y, ExecWithin w code (initial romBase supplyBase rawBase motifs mem) y
        (36 * (motifs * 32) + 2) ∧
      (∀ (i : Fin motifs) (c : Fin 32), usesSupply layout c →
        y.mem (rawBase + (i.val * 32 + c.val)) = pointer layout supplyBase mem i.val c) ∧
      (∀ (i : Fin motifs) (c : Fin 32), ¬usesSupply layout c →
        y.mem (rawBase + (i.val * 32 + c.val)) = mem (rawBase + (i.val * 32 + c.val))) ∧
      ∀ a, a < rawBase ∨ rawBase + motifs * 32 ≤ a → y.mem a = mem a := by
  let total := motifs * 32
  let src (m : ℕ → ℕ) :=
    (∀ a < rawBase, m a = mem a) ∧
    ∀ i < total, PartyRecordOrder.words layout ⟨i % 32, Nat.mod_lt _ (by decide)⟩ 2 < 2 →
      m (rawBase + i) = mem (rawBase + i)
  let output := value layout supplyBase rawBase mem
  have scalarStep (m : ℕ → ℕ) (j : ℕ) (source : src m) (hj : j < total) :
      ∃ y, ExecWithin w scalar ⟨Function.update (params romBase supplyBase rawBase 0) index j, m⟩
        y 14 ∧ y.mem = m ∧ y.regs answer = output j := by
    have kept := stored.congr_prefix romEnd source.1
    obtain ⟨y, run, same, out⟩ :=
      scalar_exec layout ⟨j, hj⟩ m kept romEnd supplyEnd fit
    refine ⟨y, run, same, out.trans ?_⟩
    dsimp only [output, value]
    split
    · have qb : j / 32 < motifs := (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).2 hj
      have eb := PartyRecordOrder.NativeRom.words_lt layout ⟨j % 32, Nat.mod_lt _ (by decide)⟩ 3
      apply source.1
      omega
    · rename_i h
      exact source.2 j hj (Nat.lt_of_not_ge h)
  have preserves (m : ℕ → ℕ) (j : ℕ) (source : src m) (_hj : j < total) :
      src (Function.update m (rawBase + j) (output j)) := by
    refine ⟨fun a ha => ?_, fun k hk ht => ?_⟩
    · rw [Function.update_of_ne (show a ≠ rawBase + j by omega)]
      exact source.1 a ha
    · by_cases eq : k = j
      · subst k
        rw [Function.update_self]
        exact ite_eq_right (Nat.not_le_of_gt ht)
      · rw [Function.update_of_ne (show rawBase + k ≠ rawBase + j by omega)]
        exact source.2 k hk ht
  obtain ⟨y, run, result, frame⟩ := OutputTape.loop_exec (ticks := 14) scalar
    (params romBase supplyBase rawBase 0) index answer rawBase total mem output src
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ scalarStep preserves fit
  have storedAt (i : Fin motifs) (c : Fin 32) :
      y.mem (rawBase + (i.val * 32 + c.val)) =
        (if 2 ≤ PartyRecordOrder.words layout c 2 then pointer layout supplyBase mem i.val c
         else mem (rawBase + (i.val * 32 + c.val))) := by
    have iLt := i.isLt
    have cLt := c.isLt
    have ij : i.val * 32 + c.val < total := by dsimp [total]; omega
    have q : (i.val * 32 + c.val) / 32 = i.val := by omega
    have rem : (⟨(i.val * 32 + c.val) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = c := by
      apply Fin.ext
      change (i.val * 32 + c.val) % 32 = c.val
      omega
    rw [result _ ij]
    dsimp only [output, value]
    rw [q, rem]
  exact ⟨y, run, fun i c h => (storedAt i c).trans (ite_eq_left h),
    fun i c h => (storedAt i c).trans (ite_eq_right h), frame⟩

end NativePreparedSupplyPointers
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

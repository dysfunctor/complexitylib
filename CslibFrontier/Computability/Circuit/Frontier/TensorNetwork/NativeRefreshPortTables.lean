/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshHandoff
import CslibFrontier.Computability.WordRAM.CodeSize
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.ScratchInput
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWidthTable
import Mathlib.Data.List.GetD

/-!
# Fixed public port templates for the numbered degree refresh

The actual fixed port rotation, slot numbering and edge numbering determine the
literal words of two tiny programs. Their destinations are supplied as register
parameters. The programs need no term, graph data, or raw indices in memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables

open WordRAM PortRefresh RotationMap PlacementTable

private abbrev cursor : Fin 3 := 0
private abbrev storeValue : Fin 3 := 1
private abbrev one : Fin 3 := 2

private def putLiteral (word : ℕ) : Code .exact 3 := ram_exact[
  storeValue ← #word; *cursor ← storeValue; cursor ← cursor + one]

private def putWords : List ℕ → Code .exact 3
  | [] => .op (.copy cursor cursor)
  | word :: words => .seq (putLiteral word) (putWords words)

private def writerInput (base : ℕ) (mem : ℕ → ℕ) : Data 3 :=
  ⟨![base, 0, 1], mem⟩

private theorem putWords_size (words : List ℕ) : (putWords words).size = 3 * words.length + 1 := by
  induction words with
  | nil => rfl
  | cons a as ih =>
    change 3 + (putWords as).size = 3 * (as.length + 1) + 1
    rw [ih]
    omega

private theorem putWords_exec {w : ℕ} (words : List ℕ) (x : Data 3)
    (atOne : x.regs one = 1) (room : Fits w (x.regs cursor + words.length))
    (values : ∀ a ∈ words, Fits w a) :
    ∃ y, ExecWithin w (putWords words) x y (3 * words.length + 1) ∧
      y.mem = ScratchInput.installPrefix x.mem (words.getD · 0) (x.regs cursor) words.length := by
  induction words generalizing x with
  | nil =>
    refine ⟨x.set cursor (x.regs cursor), ExecWithin.copy, ?_⟩
    simp [ScratchInput.installPrefix_zero]
  | cons word words ih =>
    let base := x.regs cursor
    let y := (((x.set storeValue word).write base word).set cursor (base + 1))
    have incFit : Fits w (base + 1) := room.of_le (by simp [base])
    have wordFit := values word List.mem_cons_self
    have headRun : Exec w (putLiteral word) x y 3 := by
      apply WP.Exact.exec
      wram_exec [putLiteral, atOne, wordFit, show x.regs cursor = base from rfl, incFit, y]
      rfl
    have yOne : y.regs one = 1 := atOne
    have yCursor : y.regs cursor = base + 1 := rfl
    have yMem : y.mem = Function.update x.mem base word := rfl
    have room' : Fits w (y.regs cursor + words.length) := by
      rw [yCursor, Nat.add_assoc, Nat.add_comm 1]
      exact room
    obtain ⟨z, rest, bytes⟩ := ih y yOne room' (fun a ha => values a (List.mem_cons_of_mem _ ha))
    have run : ExecWithin w (putWords (word :: words)) x z (3 + (3 * words.length + 1)) :=
      headRun.within.seq rest
    refine ⟨z, run.mono (by simp only [List.length_cons]; omega), ?_⟩
    rw [bytes, yCursor, yMem, ScratchInput.installPrefix_cons]
    rfl

variable {p restored pad edges : ℕ} {D : Type}

private def tableWords {rows : ℕ} (entry : Fin (rows) → Fin restored → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (rows * restored) =>
    let (port, slot) := finProdFinEquiv.symm i
    entry port slot

private theorem tableWords_length {rows : ℕ} (entry : Fin (rows) → Fin restored → ℕ) :
    (tableWords entry).length = rows * restored := List.length_ofFn

private theorem tableWords_at {rows : ℕ} (entry : Fin (rows) → Fin restored → ℕ)
    (port : Fin (rows)) (slot : Fin restored) :
    (tableWords entry).getD (port.val * restored + slot.val) 0 = entry port slot := by
  let i := finProdFinEquiv (port, slot)
  have atI : i.val = port.val * restored + slot.val := by
    change slot.val + restored * port.val = _
    ac_rfl
  have below : i.val < (tableWords entry).length := by
    rw [tableWords_length]
    exact i.isLt
  rw [← atI, List.getD_eq_getElem _ _ below]
  simp only [tableWords, List.getElem_ofFn]
  change (let (v, k) := finProdFinEquiv.symm i; entry v k) = _
  rw [show finProdFinEquiv.symm i = (port, slot) from finProdFinEquiv.symm_apply_apply _]

private theorem tableWords_fits {rows w : ℕ} (entry : Fin (rows) → Fin restored → ℕ)
    (fit : ∀ port slot, Fits w (entry port slot)) :
    ∀ a ∈ tableWords entry, Fits w a := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨port, slot⟩ := finProdFinEquiv.symm i
  exact fit port slot

private theorem payloadTag_le (slots : Slot D pad ≃ Fin restored) (edgeNumbers : D ≃ Fin edges)
    (port : Fin (2 ^ p)) (slot : Fin restored) :
    NativeWidths.payloadTag slots edgeNumbers port slot ≤ 2 ^ p * edges := by
  unfold NativeWidths.payloadTag
  split
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · next edge _ =>
    calc
      _ ≤ (port.val + 1) * edges := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left (edgeNumbers edge).isLt _
      _ ≤ _ := Nat.mul_le_mul_right edges port.isLt

private theorem edges_le_slots (slots : Slot D pad ≃ Fin restored) (edgeNumbers : D ≃ Fin edges) :
    edges ≤ restored := by
  let inject : Fin edges → Fin restored := fun i => slots (.inr (.inl (edgeNumbers.symm i)))
  have hi : Function.Injective inject :=
    slots.injective.comp
      (Sum.inr_injective.comp (Sum.inl_injective.comp edgeNumbers.symm.injective))
  simpa using Fintype.card_le_of_injective inject hi

/-- The literal program depends only on the fixed port rotation and the public numberings. -/
def code (ports : RotationMap (Fin (2 ^ p)) D) (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges) : Code .exact 6 :=
  NativeOrdered.followedBy
    (putWords (tableWords (NativeWidths.payloadTag (p := p) slots edgeNumbers)))
    (putWords (tableWords (localDestination ports slots)))

/-- Only the reserved destinations enter the initial registers. -/
def initial (T : NativeHandoff.Arrays) (mem : ℕ → ℕ) : Data 6 :=
  NativeOrdered.banks (writerInput T.widths.template mem)
    (writerInput T.routes.template mem).regs

/-- Both literal tables contain one word per restored port-slot pair. -/
@[expose] def time (p restored : ℕ) : ℕ := 6 * (2 ^ p * restored) + 2

/-- The flat installer has the same instruction count as its execution clock. -/
theorem code_size (ports : RotationMap (Fin (2 ^ p)) D) (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges) : (code ports slots edgeNumbers).size = time p restored := by
  rw [code, NativeOrdered.followedBy, Code.size_seq, Code.size_rename, Code.size_rename,
    putWords_size, putWords_size, tableWords_length, tableWords_length, time]
  omega

/-- These are the exact fixed inputs read by the width and route handoff. -/
structure Stored (ports : RotationMap (Fin (2 ^ p)) D) (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges) (T : NativeHandoff.Arrays) (mem : ℕ → ℕ) : Prop where
  width (port : Fin (2 ^ p)) (slot : Fin restored) :
    mem (T.widths.template + (port.val * restored + slot.val)) =
      NativeWidths.payloadTag slots edgeNumbers port slot
  route (port : Fin (2 ^ p)) (slot : Fin restored) :
    mem (T.routes.template + (port.val * restored + slot.val)) =
      localDestination ports slots port slot

/-- Install both public tables and preserve every address outside these two banks. -/
theorem exec {w : ℕ} (ports : RotationMap (Fin (2 ^ p)) D) (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges) (T : NativeHandoff.Arrays) (mem : ℕ → ℕ)
    (layout : T.widths.template + 2 ^ p * restored ≤ T.routes.template)
    (room : Fits w (T.routes.template + 2 ^ p * restored)) :
    ∃ y, ExecWithin w (code ports slots edgeNumbers) (initial T mem) y (time p restored) ∧
      Stored ports slots edgeNumbers T y.mem ∧
      ∀ a, (a < T.widths.template ∨ T.widths.template + 2 ^ p * restored ≤ a) →
        (a < T.routes.template ∨ T.routes.template + 2 ^ p * restored ≤ a) → y.mem a = mem a := by
  let aWords := tableWords (NativeWidths.payloadTag (p := p) slots edgeNumbers)
  let bWords := tableWords (localDestination ports slots)
  let x := writerInput T.widths.template mem
  let count := 2 ^ p * restored
  have aLen : aWords.length = count := tableWords_length _
  have bLen : bWords.length = count := tableWords_length _
  have aRoom : Fits w (x.regs cursor + aWords.length) := by
    change Fits w (T.widths.template + aWords.length)
    rw [aLen]
    exact room.of_le (layout.trans (Nat.le_add_right ..))
  have wordsRoom := room.of_le (Nat.le_add_left ..)
  have aFit := tableWords_fits (NativeWidths.payloadTag (p := p) slots edgeNumbers)
    (fun v k => wordsRoom.of_le ((payloadTag_le slots edgeNumbers v k).trans
      (Nat.mul_le_mul_left _ (edges_le_slots slots edgeNumbers))))
  have bFit := tableWords_fits (localDestination ports slots)
    (fun v k => wordsRoom.of_le (localDestination_lt ports slots v k).le)
  obtain ⟨a, putA, memA⟩ := putWords_exec aWords x rfl aRoom aFit
  let inputB := writerInput T.routes.template a.mem
  have bRoom : Fits w (inputB.regs cursor + bWords.length) := by
    change Fits w (T.routes.template + bWords.length)
    rw [bLen]
    exact room
  obtain ⟨b, putB, memB⟩ := putWords_exec bWords inputB rfl bRoom bFit
  obtain ⟨y, run, lastMem⟩ := NativeOrdered.followedBy_exec
    (regs := (writerInput T.routes.template mem).regs) putA putB
  have readA (j : ℕ) (hj : j < count) : a.mem (T.widths.template + j) = aWords.getD j 0 := by
    rw [memA]
    exact ScratchInput.installPrefix_read (aLen.symm ▸ hj)
  have readB (j : ℕ) (hj : j < count) : b.mem (T.routes.template + j) = bWords.getD j 0 := by
    rw [memB]
    exact ScratchInput.installPrefix_read (bLen.symm ▸ hj)
  have frameA (a' : ℕ) (out : a' < T.widths.template ∨ T.widths.template + count ≤ a') :
      a.mem a' = mem a' := by
    rw [memA]
    apply ScratchInput.installPrefix_outside
    change a' < T.widths.template ∨ T.widths.template + aWords.length ≤ a'
    rw [aLen]
    exact out
  have frameB (a' : ℕ) (out : a' < T.routes.template ∨ T.routes.template + count ≤ a') :
      b.mem a' = a.mem a' := by
    rw [memB]
    apply ScratchInput.installPrefix_outside
    change a' < T.routes.template ∨ T.routes.template + bWords.length ≤ a'
    rw [bLen]
    exact out
  refine ⟨y, ?_, ⟨?_, ?_⟩, ?_⟩
  · apply run.mono
    rw [aLen, bLen, time]
    omega
  · intro port slot
    have lt := NativeWidths.rowIndex port slot
    rw [lastMem, frameB _ (.inl ((Nat.add_lt_add_left lt _).trans_le layout)), readA _ lt]
    exact tableWords_at _ port slot
  · intro port slot
    rw [lastMem, readB _ (NativeWidths.rowIndex port slot)]
    exact tableWords_at _ port slot
  · intro atCell outA outB
    rw [lastMem, frameB _ outB, frameA _ outA]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables

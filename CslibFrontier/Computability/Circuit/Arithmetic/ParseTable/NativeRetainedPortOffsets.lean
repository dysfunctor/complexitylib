/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Read four original incidence offsets from the retained terminal descriptor -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors.PortOffsets

open WordRAM
open SixPartyLayout.NativeMotifInput
open TerminalRecordGather

private abbrev index : Fin 10 := 0
private abbrev limit : Fin 10 := 1
private abbrev rows : Fin 10 := 2
private abbrev keys : Fin 10 := 3
private abbrev base : Fin 10 := 4
private abbrev out : Fin 10 := 5
private abbrev three : Fin 10 := 6
private abbrev one : Fin 10 := 7
private abbrev ptr : Fin 10 := 8
private abbrev value : Fin 10 := 9

private def visit : Code .exact 10 :=
  .seq (.op (.exactBin .add ptr keys index)) <|
  .seq (.op (.load value ptr)) <|
  .seq (.op (.exactBin .mul ptr value three)) <|
  .seq (.op (.exactBin .add ptr rows ptr)) <|
  .seq (.op (.exactBin .add ptr ptr one)) <|
  .seq (.op (.load value ptr)) <|
  .seq (.op (.exactBin .sub value value base)) <|
  .seq (.op (.exactBin .add ptr out index)) <|
  .seq (.op (.store ptr value)) (.op (.exactBin .add index index one))

/-- The four physical terminal row numbers select the recorded destination column.
Offsets are relative to the packed tape base used by the original verifiers. -/
def code : Code .exact 10 := .loop (.lt index limit) visit

@[expose] def initial (table portRows packed target : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![0, 4, table, portRows, packed, target, 3, 1, 0, 0], mem⟩

/-- Read the four original cut bases in one fixed 50-tick pass. The row numbers and
terminal descriptors can share the retained image below the output reservation. -/
theorem code_exec {A : Type} {n w table portRows packed target : ℕ} {mem : ℕ → ℕ}
    {layout : FieldTape A n} {source : Fin n → ℕ} (image : RowImage layout table packed mem source)
    (portRow : Fin 4 → Fin n) (keyRead : ∀ i : Fin 4, mem (portRows + i.val) = (portRow i).val)
    (keysBelow : portRows + 4 ≤ target) (packedBelow : packed ≤ target)
    (fit : Fits w (target + 4)) (endFit : Fits w (packed + layout.extent)) :
    ∃ y, ExecWithin w code (initial table portRows packed target mem) y 50 ∧
      (∀ i : Fin 4, y.mem (target + i.val) = (layout.numberedSlice (portRow i)).start) ∧
      ∀ a, a < target ∨ target + 4 ≤ a → y.mem a = mem a := by
  let offset (i : Fin 4) := (layout.numberedSlice (portRow i)).start
  let P (j : ℕ) (x : Data 10) :=
    x.regs limit = 4 ∧ x.regs rows = table ∧ x.regs keys = portRows ∧
      x.regs base = packed ∧ x.regs out = target ∧ x.regs three = 3 ∧ x.regs one = 1 ∧
      (∀ i : Fin 4, i.val < j → x.mem (target + i.val) = offset i) ∧
      ∀ a, a < target ∨ target + j ≤ a → x.mem a = mem a
  have step (x : Data 10) (state : P (x.regs index) x) (bound : x.regs index < 4) :
      ∃ z, ExecWithin w visit x z 10 ∧ P (x.regs index + 1) z ∧
        z.regs index = x.regs index + 1 := by
    obtain ⟨count, tableAt, keysAt, baseAt, outAt, threeAt, oneAt, written, outside⟩ := state
    let i : Fin 4 := ⟨x.regs index, bound⟩
    let row := (portRow i).val
    have rowLt : row < n := (portRow i).isLt
    have tableBelow := image.before
    have rowAddr : table + 3 * row + 1 < target := by omega
    have rowRead : x.mem (table + 3 * row + 1) = packed + offset i :=
      (outside _ (.inl rowAddr)).trans (image.destinationWord (portRow i))
    have keyAt : x.mem (portRows + i.val) = row :=
      (outside _ (.inl (by omega))).trans (keyRead i)
    have ptrFit : Fits w (portRows + i.val) := fit.of_le (by omega)
    have mulFit : Fits w (3 * row) := fit.of_le (by omega)
    have tableFit : Fits w (table + 3 * row) := fit.of_le (by omega)
    have rowFit : Fits w (table + 3 * row + 1) := fit.of_le (by omega)
    have small : offset i ≤ layout.extent :=
      (Nat.le_add_right ..).trans (layout.numberedSlice (portRow i)).endpoint
    have valueFit : Fits w (packed + offset i - packed) := endFit.of_le (by omega)
    have outFit : Fits w (target + i.val) := fit.of_le (by omega)
    have nextFit : Fits w (i.val + 1) := fit.of_le (by omega)
    let z := ((((x.set ptr (target + i.val)).set value (offset i)).write
      (target + i.val) (offset i)).set index (i.val + 1))
    have run : Exec w visit x z 10 := by
      have ix : x.regs index = i.val := rfl
      have mulFit' : Fits w (row * 3) := by simpa only [Nat.mul_comm] using mulFit
      refine WP.Exact.exec ?_
      wram_exec [visit, ix, tableAt, keysAt, baseAt, outAt, threeAt, oneAt, keyAt,
        ptrFit, mulFit', Nat.mul_comm row 3, tableFit, rowFit, rowRead, valueFit, outFit,
        nextFit, Nat.add_sub_cancel_left]
      apply Data.ext
      · funext r
        fin_cases r <;> rfl
      · rfl
    have keep (r : Fin 10) (hptr : r ≠ ptr) (hv : r ≠ value) (hi : r ≠ index) :
        z.regs r = x.regs r :=
      (Data.set_regs_of_ne hi _).trans
        ((Data.set_regs_of_ne hv _).trans (Data.set_regs_of_ne hptr _))
    refine ⟨z, run.within, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Data.set_regs_self ..⟩
    · exact (keep _ (by decide) (by decide) (by decide)).trans count
    · exact (keep _ (by decide) (by decide) (by decide)).trans tableAt
    · exact (keep _ (by decide) (by decide) (by decide)).trans keysAt
    · exact (keep _ (by decide) (by decide) (by decide)).trans baseAt
    · exact (keep _ (by decide) (by decide) (by decide)).trans outAt
    · exact (keep _ (by decide) (by decide) (by decide)).trans threeAt
    · exact (keep _ (by decide) (by decide) (by decide)).trans oneAt
    · intro j hj
      change j.val < i.val + 1 at hj
      change Function.update x.mem (target + i.val) (offset i) (target + j.val) = offset j
      by_cases same : j = i
      · rw [same, Function.update_self]
      · have ne := Fin.val_ne_of_ne same
        rw [Function.update_of_ne (by omega)]
        exact written j (show j.val < i.val by omega)
    · intro a ha
      change a < target ∨ target + (i.val + 1) ≤ a at ha
      change Function.update x.mem (target + i.val) (offset i) a = mem a
      rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]
      exact outside a (ha.imp_right fun h => show target + i.val ≤ a by omega)
  have start : P ((initial table portRows packed target mem).regs index)
      (initial table portRows packed target mem) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ => rfl⟩
  obtain ⟨y, run, result, _⟩ := ExecWithin.loop_count (N := 4) (T := 10) P
    (fun _ h => h.1) step (by change 0 ≤ 4; decide) start
  exact ⟨y, run, fun i => result.2.2.2.2.2.2.2.1 i i.isLt, result.2.2.2.2.2.2.2.2⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors.PortOffsets

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamWriter
public import CslibFrontier.Computability.WordRAM.Trace.JobIssuance
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# A fixed checked public job writer step

The dispatcher uses the same native exact-basis code on every public tick. An ordinary
slot leaves the writer untouched. The three job commands call the native record handlers;
malformed tag, order and payload checks set the failure flag instead.

* `dispatchCode_exec`: a fixed writer controller with a bound linear in the header width.
* `dispatchData_command`: the effect of the controller on the command emitted by a slot.
* `dispatchData_external`: registers outside the writer and its status flags are preserved.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

/-- The writer's twelve registers are the first twelve of the checked command bank. -/
abbrev bank : Reg ↪ Fin 19 := Fin.castAddEmb 7

namespace DispatchReg

/-- Opcode of the next command, or zero for an ordinary public tick. -/
abbrev mode : Fin 19 := 12
/-- Whether a record is currently open. -/
abbrev active : Fin 19 := 13
/-- Maximum number of payload bits in a record. -/
abbrev cap : Fin 19 := 14
/-- Sticky rejection flag for malformed commands. -/
abbrev failed : Fin 19 := 15
/-- Literal zero for command tests. -/
abbrev zero : Fin 19 := 16
/-- Literal two for command tests. -/
abbrev two : Fin 19 := 17
/-- Literal three for command tests. -/
abbrev three : Fin 19 := 18

end DispatchReg

open DispatchReg

/-- The command tag used by `dispatchCode`. -/
def commandTag : Option Command → ℕ
  | none => 0
  | some .beginJob => 1
  | some (.bit _) => 2
  | some .endJob => 3

private def noCommand : Code .exact 19 := .op (.copy active active)
private def rejectCommand : Code .exact 19 := .op (.const failed 1)
private def callBegin : Code .exact 19 := beginCode.rename bank
private def callAppend : Code .exact 19 := appendCode.rename bank
private def callClose : Code .exact 19 := closeCode.rename bank

private def checkedBegin : Code .exact 19 :=
  .branch (.eq active zero) (.seq callBegin (.op (.const active 1))) rejectCommand

private def checkedAppend : Code .exact 19 :=
  .branch (.eq active (bank Reg.one))
    (.branch (.lt (bank Reg.len) cap)
      (.branch (.lt (bank Reg.payload) two) callAppend rejectCommand) rejectCommand)
    rejectCommand

private def checkedClose : Code .exact 19 :=
  .branch (.eq active (bank Reg.one)) (.seq callClose (.op (.const active 0))) rejectCommand

/-- One fixed instruction block dispatches the emitted action. It rejects nested starts,
unmatched closes, invalid payload words and payloads extending past the per-job limit. -/
def dispatchCode : Code .exact 19 :=
  .branch (.eq mode zero) noCommand <|
    .branch (.eq mode (bank Reg.one)) checkedBegin <|
      .branch (.eq mode two) checkedAppend <|
        .branch (.eq mode three) checkedClose rejectCommand

private def restore (new : Data 12) (old : Data 19) : Data 19 :=
  ⟨fun i => Fin.addCases (motive := fun _ => ℕ) new.regs
    (fun j : Fin 7 => old.regs (Fin.natAdd 12 j)) i, new.mem⟩

private theorem restore_eq (new : Data 12) (old : Data 19) :
    restore new old = new.extend bank old := by
  apply Data.ext
  · funext i
    refine Fin.addCases (motive := fun i => (restore new old).regs i = (new.extend bank old).regs i)
      (fun j => ?_) (fun j : Fin 7 => ?_) i
    · have he := (bank.injective.extend_apply new.regs old.regs j).symm
      rw [show bank j = Fin.castAdd 7 j from rfl] at he
      simpa only [restore, Fin.addCases_left, Data.extend] using he
    · have h : ¬ ∃ i, bank i = Fin.natAdd 12 j := by
        rintro ⟨i, he⟩
        have ha : i.val = 12 + j.val := congrArg Fin.val he
        omega
      simpa only [restore, Fin.addCases_right, Data.extend] using
        (Function.extend_apply' new.regs old.regs _ h).symm
  · rfl

/-- Successful begin with the writer bank updated and its open flag set. -/
def openData (x : Data 19) : Data 19 :=
  (restore (beginData (x.comap bank)) x).set active 1

/-- Successful append using the supplied payload register. -/
def bitData (x : Data 19) : Data 19 :=
  restore (appendData (x.comap bank)) x

/-- Successful end with the header written and its open flag cleared. -/
def endData (x : Data 19) : Data 19 :=
  (restore (closeData (x.comap bank)) x).set active 0

/-- The exact state change of a command. A rejected action changes only the failure flag. -/
def dispatchData (x : Data 19) : Data 19 :=
  if x.regs mode = 0 then x
  else if x.regs mode = 1 then
    if x.regs active = 0 then openData x else x.set failed 1
  else if x.regs mode = 2 then
    if x.regs active = 1 ∧ x.regs (bank Reg.len) < x.regs cap ∧
        x.regs (bank Reg.payload) < 2 then bitData x else x.set failed 1
  else if x.regs mode = 3 then
    if x.regs active = 1 then endData x else x.set failed 1
  else x.set failed 1

/-- The usual word and cursor bounds sufficient for all native handlers. -/
structure HandlerBounds (w : ℕ) (x : Data 19) : Prop where
  /-- A nonzero native word width holds the Boolean literals. -/
  widthPos : w ≠ 0
  /-- The chunk cursor does not exceed the chunk end. -/
  pointer : x.regs (bank Reg.cursor) ≤ x.regs (bank Reg.limit)
  /-- The maximum record length can accommodate the header and start bit. -/
  marker : 1 + x.regs (bank Reg.width) ≤ x.regs (bank Reg.largest)
  /-- A chunk can hold the largest record. -/
  reservation : x.regs (bank Reg.largest) ≤ x.regs (bank Reg.chunk)
  /-- The address arithmetic can reserve another chunk. -/
  nextChunk : Fits w (x.regs (bank Reg.limit) + x.regs (bank Reg.chunk))
  /-- The next payload cell address fits. -/
  nextCell : Fits w (x.regs (bank Reg.cursor) + 1)
  /-- An extra payload bit's length fits. -/
  nextLength : Fits w (x.regs (bank Reg.len) + 1)
  /-- The stored header extent fits. -/
  header : Fits w (x.regs (bank Reg.header) + x.regs (bank Reg.width))
  /-- The one register used by the writer and dispatcher really holds one. -/
  one : x.regs (bank Reg.one) = 1
  /-- The opcode constant zero. -/
  zero : x.regs DispatchReg.zero = 0
  /-- The opcode constant two. -/
  two : x.regs DispatchReg.two = 2
  /-- The opcode constant three. -/
  three : x.regs DispatchReg.three = 3

private theorem callBegin_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    Exec w callBegin x (restore (beginData (x.comap bank)) x) 8 := by
  rw [restore_eq]
  exact (beginCode_exec w (x.comap bank) h.pointer h.marker h.reservation h.nextChunk h.one).rename
    bank.injective

private theorem callAppend_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    Exec w callAppend x (bitData x) 3 := by
  rw [bitData, restore_eq]
  exact (appendCode_exec w (x.comap bank) h.one h.nextCell h.nextLength).rename bank.injective

private theorem callClose_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    Exec w callClose x (restore (closeData (x.comap bank)) x)
      (6 * x.regs (bank Reg.width) + 4) := by
  rw [restore_eq]
  exact (closeCode_exec w (x.comap bank) h.one h.header (h.nextLength.of_le (Nat.le_succ _))).rename
    bank.injective

private theorem checkedBegin_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    ExecWithin w checkedBegin x (if x.regs active = 0 then openData x else x.set failed 1) 10 := by
  by_cases hs : x.regs active = 0
  · have ht : (Cond.eq active zero).Holds x := by simp [Cond.Holds, h.zero, hs]
    rw [ite_eq_left hs]
    exact (Exec.branch_pos ht
      ((callBegin_exec w x h).seq (Exec.const (fits_one h.widthPos)))).within
  · have ht : ¬ (Cond.eq active zero).Holds x := by simp [Cond.Holds, h.zero, hs]
    rw [ite_eq_right hs]
    exact (Exec.branch_neg ht (Exec.const (fits_one h.widthPos))).within.mono (by decide)

private theorem checkedAppend_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    ExecWithin w checkedAppend x (if x.regs active = 1 ∧ x.regs (bank Reg.len) < x.regs cap ∧
      x.regs (bank Reg.payload) < 2 then bitData x else x.set failed 1) 9 := by
  refine WP.execWithin ?_
  wram_exec [checkedAppend, rejectCommand, h.one, h.two, fits_one h.widthPos]
  · refine WP.of_execWithin (callAppend_exec w x h).within ?_
    simp_all
  all_goals simp_all

private theorem checkedClose_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    ExecWithin w checkedClose x (if x.regs active = 1 then endData x else x.set failed 1)
      (6 * x.regs (bank Reg.width) + 6) := by
  by_cases hs : x.regs active = 1
  · have ht : (Cond.eq active (bank Reg.one)).Holds x := by simp [Cond.Holds, h.one, hs]
    rw [ite_eq_left hs]
    have he : Exec w checkedClose x (endData x) (6 * x.regs (bank Reg.width) + 4 + 1 + 1) :=
      Exec.branch_pos ht ((callClose_exec w x h).seq (Exec.const (fits_zero w)))
    exact he.within.mono (by omega)
  · have ht : ¬ (Cond.eq active (bank Reg.one)).Holds x := by simp [Cond.Holds, h.one, hs]
    rw [ite_eq_right hs]
    exact (Exec.branch_neg ht (Exec.const (fits_one h.widthPos))).within.mono (by omega)

/-- The dispatcher executes the exact checked state transition in time linear in the
record's header width, with the same code for every public command. -/
theorem dispatchCode_exec (w : ℕ) (x : Data 19) (h : HandlerBounds w x) :
    ExecWithin w dispatchCode x (dispatchData x) (6 * x.regs (bank Reg.width) + 16) := by
  refine WP.execWithin ?_
  wram_exec [dispatchCode, noCommand, rejectCommand, h.zero, h.one, h.two, h.three,
    fits_one h.widthPos]
  · simp [dispatchData, hc, Data.set_eq_self]
  · refine WP.of_execWithin (checkedBegin_exec w x h) ?_
    simp_all [dispatchData]
  · refine WP.of_execWithin (checkedAppend_exec w x h) ?_
    simp_all [dispatchData]
  · refine WP.of_execWithin (checkedClose_exec w x h) ?_
    simp_all [dispatchData]
  · simp_all [dispatchData]

/-- The dispatcher's branch conditions evaluated on the public command emitted by a slot. -/
theorem dispatchData_command (x : Data 19) (command : Option Command)
    (htag : x.regs mode = commandTag command)
    (hbit : ∀ b, command = some (.bit b) → x.regs (bank Reg.payload) = b.toNat) :
    dispatchData x = match command with
      | none => x
      | some .beginJob => if x.regs active = 0 then openData x else x.set failed 1
      | some (.bit _) => if x.regs active = 1 ∧ x.regs (bank Reg.len) < x.regs cap then
          bitData x else x.set failed 1
      | some .endJob => if x.regs active = 1 then endData x else x.set failed 1 := by
  cases command with
  | none => simp [dispatchData, htag, commandTag]
  | some c =>
    cases c with
    | beginJob => simp [dispatchData, htag, commandTag]
    | bit b =>
      have hb : b.toNat < 2 := (Bool.toNat_le b).trans_lt (by decide)
      simp [dispatchData, htag, commandTag, hbit b rfl, hb]
    | endJob => simp [dispatchData, htag, commandTag]

private theorem restore_outer (new : Data 12) (old : Data 19) {i : Fin 19}
    (hi : i ∉ Set.range bank) : (restore new old).regs i = old.regs i := by
  rw [restore_eq]
  exact Function.extend_apply' new.regs old.regs i hi

/-- The dispatch bank leaves all original registers outside its writer state untouched. -/
theorem dispatchData_external (x : Data 19) {i : Fin 19}
    (hi : i ∉ Set.range bank) (ha : i ≠ active) (hf : i ≠ failed) :
    (dispatchData x).regs i = x.regs i := by
  unfold dispatchData
  split
  · rfl
  · split
    · split <;> simp [openData, Function.update_of_ne, ha, hf, restore_outer _ _ hi]
    · split
      · split <;> simp [bitData, Function.update_of_ne, hf, restore_outer _ _ hi]
      · split
        · split <;> simp [endData, Function.update_of_ne, ha, hf, restore_outer _ _ hi]
        · simp [Function.update_of_ne hf]

end Cslib.WordRAM.RegisterTrace.Jobs.Writer

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalArithmetic
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.RegisterCopy
import Mathlib.Tactic.FinCases

/-!
# Native chronological control and writeback together

The fixed verifier evaluates both datapath banks on the decoded predecessor,
instruction operands, and current slot. The result is a native action packet,
one arithmetic word, and its overflow flag. The theorem identifies how the
remaining public arithmetic columns use either the old register or the
computed writeback.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Datapath

open PublicControl RowAdjacency

private abbrev actionBank : Fin 26 → Fin 51 := Fin.castAdd 25
private abbrev arithmeticBank : Fin 25 → Fin 51 := Fin.natAdd 26

/-- Native action and arithmetic code over separate working registers. -/
def code : Code .exact 51 :=
  .seq (Action.Clocked.code.rename actionBank) (Arithmetic.Clocked.code.rename arithmeticBank)

/-- Read the native action packet. -/
def action (x : Data 51) : Packet := Action.Clocked.output (x.comap (Fin.castAdd 25))

/-- The predecessor status retained by native instruction evaluation. -/
abbrev status : Fin 51 := Fin.castAdd 25 Action.Clocked.status

/-- The predecessor PC or terminal value retained by native instruction evaluation. -/
abbrev pcWord : Fin 51 := Fin.castAdd 25 Action.Clocked.returned

/-- The decoded destination of the instruction. -/
abbrev destination : Fin 51 := Fin.castAdd 25 Action.Clocked.destination

/-- Arithmetic writeback word. -/
abbrev value : Fin 51 := Fin.natAdd 26 Arithmetic.Clocked.value

/-- Arithmetic overflow flag. -/
abbrev fault : Fin 51 := Fin.natAdd 26 Arithmetic.Clocked.fault

/-- Install the decoded status, value/PC, operands and local binary/load slot. -/
def initial (w status ret : ℕ) (f : Uniform.Record) (operA operB operC : ℕ)
    (slot : BinaryChoice.Slot w) (mem : ℕ → ℕ) : Data 51 :=
  BucketLaunch.pair (Action.Clocked.initial status ret f operA operB slot.1 slot.2.val mem)
    (Arithmetic.Clocked.initial w status f.opcode f.second operB operC mem)

/-- The action, arithmetic word and fault leave the physical row packet
untouched, and together specify the clock's complete arithmetic and action
buses for either a running or terminal predecessor. -/
theorem exec_tick {m r k w : ℕ} (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (before now : BitString (Clock.tickWidth r k w))
    (mem : ℕ → ℕ) (wide : Fits m (Arithmetic.budget w)) :
    let row := Clock.rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val⟩
    let pred : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    let f := Action.boundedFields w (fields p[s.pc]?)
    let slot := Clock.slotPart now
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) slot
    ∃ y, ExecWithin m code (initial w (row .status).val (row .value).val f
          (register pred f.first) (register pred f.second) (register pred f.third) slot mem) y 63 ∧
      y.mem = mem ∧ action y = z.action ∧ y.regs fault = z.fault.toNat ∧
      (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
      (∀ i, z.arithmetic i = if (row .status).val = 0 then
        (if i.val = f.first then y.regs value else pred.regs i) else 0) ∧
      y.regs status = (row .status).val ∧ y.regs pcWord = (row .value).val ∧
      y.regs destination = f.first := by
  intro row s pred f slot z
  let x := initial w (row .status).val (row .value).val f
    (register pred f.first) (register pred f.second) (register pred f.third) slot mem
  have h12 : Fits m 12 := wide.of_le (by unfold Arithmetic.budget; omega)
  have hA : actionBank.Injective := Fin.castAdd_injective _ _
  have hB : arithmeticBank.Injective := Fin.natAdd_injective _ _
  have sep (i : Fin 26) (j : Fin 25) : actionBank i ≠ arithmeticBank j :=
    Fin.castAdd_ne_natAdd i j
  let left := Action.Clocked.initial (row .status).val (row .value).val f
    (register pred f.first) (register pred f.second) slot.1 slot.2.val mem
  let right := Arithmetic.Clocked.initial w (row .status).val f.opcode f.second
    (register pred f.second) (register pred f.third) mem
  have haView : x.comap actionBank = left := by
    apply Data.ext
    · funext j
      simp only [x, left, initial, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
    · rfl
  obtain ⟨a, ha, ham, hav⟩ := Action.Clocked.exec_tick control alu p before now mem h12
  have ha' : ExecWithin m Action.Clocked.code left a 36 := ha
  let b := a.extend actionBank x
  have runA : ExecWithin m (Action.Clocked.code.rename actionBank) x b 36 :=
    (haView.symm ▸ ha').rename hA
  have hbView : b.comap arithmeticBank = right := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _ (fun i => sep i j)]
      simp only [x, right, initial, BucketLaunch.pair, Fin.addCases_right]
    · exact ham.trans (Arithmetic.Clocked.initial_mem w (row .status).val f.opcode f.second
        (register pred f.second) (register pred f.third) mem).symm
  obtain ⟨c, hc, hcm, hcf, hcc, hcv⟩ :=
    Arithmetic.Clocked.exec_tick control alu p before now mem wide
  have hc' : ExecWithin m Arithmetic.Clocked.code right c 27 := hc
  let y := c.extend arithmeticBank b
  have runB : ExecWithin m (Arithmetic.Clocked.code.rename arithmeticBank) b y 27 :=
    (hbView.symm ▸ hc').rename hB
  have haPost : y.comap actionBank = a := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne c b _ (fun i => (sep j i).symm)]
      exact Data.extend_regs_of_eq hA a x _ _ rfl
    · exact hcm.trans ham.symm
  have hValue : y.regs value = c.regs Arithmetic.Clocked.value :=
    Data.extend_regs_of_eq hB c b _ _ rfl
  have hFault : y.regs fault = c.regs Arithmetic.Clocked.fault :=
    Data.extend_regs_of_eq hB c b _ _ rfl
  have retained := Action.Clocked.retained_inputs ha
  refine ⟨y, runA.seq runB, hcm, ?_, hFault.trans hcf, hcc, ?_, ?_⟩
  · change Action.Clocked.output (y.comap actionBank) = _
    rw [haPost, hav]
  · intro j
    rw [hValue]
    exact hcv j
  · change (y.comap actionBank).regs Action.Clocked.status = _ ∧
      (y.comap actionBank).regs Action.Clocked.returned = _ ∧
      (y.comap actionBank).regs Action.Clocked.destination = _
    rw [haPost]
    exact retained

namespace Install

private def destination : Fin 14 → Fin 51 :=
  ![0, 1, 2, 3, 4, 5, 6, 23, 24, 26, 27, 28, 29, 50]

private def argument : Fin 14 → Fin 11 :=
  ![0, 1, 3, 4, 5, 7, 8, 9, 10, 0, 2, 5, 6, 9]

/-- Words supplied by the native header, operand, and slot readers. -/
def inputs {w : ℕ} (state ret : ℕ) (f : Uniform.Record) (a b c : ℕ)
    (slot : BinaryChoice.Slot w) : Fin 11 → ℕ :=
  ![f.opcode, f.first, f.second, f.third, a, b, c, slot.1.toNat, slot.2.val, state, ret]

/-- Initial width and instruction constants, before loading the live inputs. -/
def template (w : ℕ) (mem : ℕ → ℕ) : Data 51 :=
  initial w 0 0 ⟨0, 0, 0, 0⟩ 0 0 0 (false, 0) mem

/-- Copy the live source words to both datapath banks, duplicating shared inputs. -/
def code {s : ℕ} (source : Fin 11 → Fin s) : Code .exact (s + 51) :=
  copyBank (Fin.castAdd 51 ∘ source ∘ argument) (Fin.natAdd s ∘ destination)
    (Fin.natAdd s (0 : Fin 51))

private theorem at_destination {w : ℕ} (state ret : ℕ) (f : Uniform.Record) (a b c : ℕ)
    (slot : BinaryChoice.Slot w) (mem : ℕ → ℕ) (i : Fin 14) :
    (initial w state ret f a b c slot mem).regs (destination i) =
      inputs state ret f a b c slot (argument i) := by
  fin_cases i <;> rfl

private theorem away_left {w : ℕ} (state ret : ℕ) (f : Uniform.Record) (a b : ℕ)
    (slot : BinaryChoice.Slot w) (mem : ℕ → ℕ) (j : Fin 26)
    (hj : ∀ i, destination i ≠ Fin.castAdd 25 j) :
    (Action.Clocked.initial state ret f a b slot.1 slot.2.val mem).regs j =
      (Action.Clocked.initial 0 0 ⟨0, 0, 0, 0⟩ 0 0 false 0 mem).regs j := by
  fin_cases j <;> first
    | rfl
    | exact False.elim (by revert hj; decide)

private theorem away_right (w state : ℕ) (f : Uniform.Record) (b c : ℕ) (mem : ℕ → ℕ)
    (j : Fin 25) (hj : ∀ i, destination i ≠ Fin.natAdd 26 j) :
    (Arithmetic.Clocked.initial w state f.opcode f.second b c mem).regs j =
      (Arithmetic.Clocked.initial w 0 0 0 0 0 mem).regs j := by
  fin_cases j <;> first
    | rfl
    | exact False.elim (by revert hj; decide)

private theorem away_from_destination {w : ℕ} (state ret : ℕ) (f : Uniform.Record) (a b c : ℕ)
    (slot : BinaryChoice.Slot w) (mem : ℕ → ℕ) (j : Fin 51)
    (hj : ∀ i, destination i ≠ j) :
    (initial w state ret f a b c slot mem).regs j = (template w mem).regs j := by
  refine Fin.addCases (m := 26) (n := 25)
    (motive := fun j => (∀ i, destination i ≠ j) →
      (initial w state ret f a b c slot mem).regs j = (template w mem).regs j)
    (fun i hi => ?_) (fun i hi => ?_) j hj
  · have hz : (0 : Fin (2 ^ w)).val = 0 := Fin.val_zero (2 ^ w)
    simpa only [initial, template, BucketLaunch.pair, Fin.addCases_left, hz] using
      away_left state ret f a b slot mem i hi
  · simpa only [initial, template, BucketLaunch.pair, Fin.addCases_right] using
      away_right w state f b c mem i hi

/-- Installation prepares exactly the starting register file of the verified datapath.
The source registers and every memory cell are preserved. -/
theorem exec {m s w : ℕ} (source : Fin 11 → Fin s) (x : Data s)
    (state ret : ℕ) (f : Uniform.Record) (a b c : ℕ) (slot : BinaryChoice.Slot w)
    (values : ∀ i, x.regs (source i) = inputs state ret f a b c slot i) :
    ∃ y, ExecWithin m (code source) (BucketLaunch.pair x (template w x.mem)) y 15 ∧
      y.comap (Fin.castAdd 51) = x ∧
      y.comap (Fin.natAdd s) = initial w state ret f a b c slot x.mem := by
  let begin := BucketLaunch.pair x (template w x.mem)
  let src := Fin.castAdd 51 ∘ source ∘ argument
  let dst := Fin.natAdd s ∘ destination
  have hdest : destination.Injective := by
    change ∀ (i j : Fin 14), destination i = destination j → i = j
    decide
  have shift : (Fin.natAdd s : Fin 51 → Fin (s + 51)).Injective :=
    Fin.natAdd_injective _ _
  have hi : dst.Injective := shift.comp hdest
  have hsep (i j : Fin 14) : src i ≠ dst j :=
    Fin.castAdd_ne_natAdd (source (argument i)) (destination j)
  obtain ⟨y, hy, hm, hgot, hkeep⟩ :=
    copyBank_exec (B := .exact) src dst (Fin.natAdd s (0 : Fin 51)) hi hsep m begin
  refine ⟨y, hy, ?_, ?_⟩
  · apply Data.ext
    · funext j
      rw [Data.comap_regs, hkeep _ (fun i =>
        (Fin.castAdd_ne_natAdd j (destination i)).symm)]
      simp only [begin, BucketLaunch.pair, Fin.addCases_left]
    · exact hm
  · apply Data.ext
    · funext j
      by_cases h : ∃ i, destination i = j
      · obtain ⟨i, rfl⟩ := h
        rw [Data.comap_regs, show Fin.natAdd s (destination i) = dst i from rfl, hgot]
        rw [at_destination]
        simpa only [begin, src, Function.comp_apply, BucketLaunch.pair, Fin.addCases_left] using
          values (argument i)
      · have hne (i : Fin 14) : destination i ≠ j := fun he => h ⟨i, he⟩
        rw [Data.comap_regs, hkeep _ (fun i e => hne i (shift e))]
        have hj := away_from_destination state ret f a b c slot x.mem j hne
        simpa only [begin, BucketLaunch.pair, Fin.addCases_right] using hj.symm
    · exact hm

end Install

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Datapath

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame
public import CslibFrontier.Computability.WordRAM.ScratchInput
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
import CslibFrontier.Probability.PMF.Uniform

/-!
# Reading the native frame under the ordered binary choices

The memory law is the pushforward of the ordered list of independent
binary choices. When all copied words are outside the written frame,
the trace reads them from the caller's original memory.
-/

public section

namespace Cslib.WordRAM.GuessFrame

open Cslib.Probability

/-- Draw exactly the specified number of ordered binary choices. -/
noncomputable def choiceLaw : ℕ → PMF (List (Fin 2))
  | 0 => PMF.pure []
  | n + 1 => (PMF.uniformOfFintype (Fin 2)).bind fun b => (choiceLaw n).map (b :: ·)

/-- The ordered native draws are a uniform fixed-length binary word. -/
theorem choiceLaw_eq_uniform (n : ℕ) :
    choiceLaw n = (PMF.uniformOfFintype (Fin n → Fin 2)).map List.ofFn := by
  induction n with
  | zero => simp [choiceLaw, PMF.map, Function.comp_def]
  | succ n ih =>
    rw [choiceLaw, ih]
    symm
    rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)),
      PMF.map_comp, ← PMF.uniformOfFintype_prod]
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.consEquiv]

/-- Evaluate the ordered choices, preserving the native order of reads and writes. -/
@[expose] def writePins : List Pin → List (Fin 2) → (ℕ → ℕ) → ℕ → (ℕ → ℕ)
  | [], _, mem, _ => mem
  | .literal b :: pins, bits, mem, i =>
    writePins pins bits (Function.update mem i b.toNat) (i + 1)
  | .read src :: pins, bits, mem, i =>
    writePins pins bits (Function.update mem i (mem src)) (i + 1)
  | .choose :: pins, bits, mem, i =>
    writePins pins bits.tail (Function.update mem i (bits.headD 0).val) (i + 1)

/-- The native output law consumes its independent choices in the pin order. -/
theorem memoryLaw_eq_choiceLaw (pins : List Pin) (mem : ℕ → ℕ) (base : ℕ) :
    memoryLaw pins mem base =
      (choiceLaw (choiceCount pins)).map (fun bits => writePins pins bits mem base) := by
  induction pins generalizing mem base with
  | nil =>
    simp [memoryLaw, choiceLaw, choiceCount, writePins]
  | cons pin pins ih =>
    cases pin with
    | literal b =>
      simpa [memoryLaw, choiceCount, writePins] using
        ih (Function.update mem base b.toNat) (base + 1)
    | read a =>
      simpa [memoryLaw, choiceCount, writePins] using
        ih (Function.update mem base (mem a)) (base + 1)
    | choose =>
      have hcount : choiceCount (.choose :: pins) = choiceCount pins + 1 := by
        simp [choiceCount]
      rw [hcount, choiceLaw, PMF.map_bind]
      simp only [memoryLaw]
      apply congrArg _
      funext bit
      rw [ih, PMF.map_comp]
      rfl

/-- The output words if every copied bit is read from the caller's original memory. -/
@[expose] def wordsOfPins : List Pin → List (Fin 2) → (ℕ → ℕ) → List ℕ
  | [], _, _ => []
  | .literal b :: pins, bits, mem => b.toNat :: wordsOfPins pins bits mem
  | .read a :: pins, bits, mem => mem a :: wordsOfPins pins bits mem
  | .choose :: pins, bits, mem => (bits.headD 0).val :: wordsOfPins pins bits.tail mem

@[simp] theorem length_wordsOfPins (pins : List Pin) (bits : List (Fin 2)) (mem : ℕ → ℕ) :
    (wordsOfPins pins bits mem).length = pins.length := by
  induction pins generalizing bits with
  | nil => rfl
  | cons pin pins ih => cases pin <;> simp [wordsOfPins, ih]

private theorem wordsOfPins_congr (pins : List Pin) (bits : List (Fin 2)) (m m' : ℕ → ℕ)
    (h : ∀ a, Pin.read a ∈ pins → m a = m' a) :
    wordsOfPins pins bits m = wordsOfPins pins bits m' := by
  induction pins generalizing bits with
  | nil => rfl
  | cons p pins ih =>
    have ht (a : ℕ) (ha : Pin.read a ∈ pins) : m a = m' a := h a (List.mem_cons_of_mem _ ha)
    cases p with
    | literal b => simp [wordsOfPins, ih _ ht]
    | choose => simp [wordsOfPins, ih _ ht]
    | read a => simp [wordsOfPins, ih _ ht, h a (List.mem_cons_self ..)]

/-- The chosen bits and the caller's words produce precisely the contiguous
payload, provided no read aliases the payload being written. -/
theorem writePins_eq_installPrefix (pins : List Pin) (bits : List (Fin 2)) (mem : ℕ → ℕ) (base : ℕ)
    (h : ∀ a, Pin.read a ∈ pins → a < base ∨ base + pins.length ≤ a) :
    writePins pins bits mem base =
      ScratchInput.installPrefix mem ((wordsOfPins pins bits mem).getD · 0) base pins.length := by
  induction pins generalizing bits mem base with
  | nil => exact (ScratchInput.installPrefix_zero _ _ _).symm
  | cons p pins ih =>
    have htail (a : ℕ) (ha : Pin.read a ∈ pins) :
        a < base + 1 ∨ base + 1 + pins.length ≤ a := by
      have hd := h a (List.mem_cons_of_mem _ ha)
      simp only [List.length_cons] at hd
      omega
    have hcopy (v : ℕ) (xs : List (Fin 2)) :
        wordsOfPins pins xs (Function.update mem base v) = wordsOfPins pins xs mem := by
      apply wordsOfPins_congr
      intro a ha
      have hd := h a (List.mem_cons_of_mem _ ha)
      exact Function.update_of_ne (by simp only [List.length_cons] at hd; omega) _ _
    have hstep (v : ℕ) (xs : List (Fin 2)) :
        writePins pins xs (Function.update mem base v) (base + 1) =
          ScratchInput.installPrefix mem ((v :: wordsOfPins pins xs mem).getD · 0)
            base (pins.length + 1) := by
      rw [ih xs _ _ htail, hcopy, ← length_wordsOfPins pins xs mem]
      exact ScratchInput.installPrefix_cons _ _ _ _
    cases p with
    | literal b => exact hstep b.toNat bits
    | read a => exact hstep (mem a) bits
    | choose => exact hstep (bits.headD 0).val bits.tail

/-- When the frame is disjoint from all reads, its memory law installs the pin count followed
by the words resolved from the choices and original memory. The reader may use any number
of registers. -/
theorem memoryLaw_installPrefix (r : ℕ) (pins : List Pin) (m : ℕ → ℕ) (b : ℕ)
    (hsep : ∀ a, Pin.read a ∈ pins → a < b ∨ b + pins.length < a) :
    memoryLaw pins (Function.update m b pins.length) (b + 1) =
      (choiceLaw (choiceCount pins)).map fun bits =>
        ScratchInput.installPrefix m ((Data.init (wordsOfPins pins bits m) : Data r).mem)
          b (pins.length + 1) := by
  rw [memoryLaw_eq_choiceLaw]
  apply congrArg ((choiceLaw (choiceCount pins)).map)
  funext bits
  let mem := Function.update m b pins.length
  have hcopy : wordsOfPins pins bits mem = wordsOfPins pins bits m := by
    apply wordsOfPins_congr
    intro a ha
    exact Function.update_of_ne (by have := hsep a ha; omega) _ _
  rw [writePins_eq_installPrefix _ _ _ _ (fun a ha => by have := hsep a ha; omega), hcopy,
    ← length_wordsOfPins pins bits m, ScratchInput.installPrefix_cons]
  congr 1
  funext i
  cases i <;> simp [Data.init_mem_zero, Data.init_mem_succ, List.getD]

/-- The native mixed template writes precisely the length and the ordered
words read by the subsequent input-frame installer. -/
theorem program_frame_law {w : ℕ} (pins : List Pin) (x : Data 4)
    (hfit : Fits w (x.regs base + pins.length + 1))
    (haddr : ∀ a, Pin.read a ∈ pins → Fits w a)
    (hsep : ∀ a, Pin.read a ∈ pins → a < x.regs base ∨ x.regs base + pins.length < a) :
    ExecRandLaw w (program pins) x (fun _ => True) (3 * pins.length + readCount pins + 5)
      (choiceCount pins) (·.mem)
      ((choiceLaw (choiceCount pins)).map fun bits =>
        ScratchInput.installPrefix x.mem ((Data.init (wordsOfPins pins bits x.mem) : Data 4).mem)
          (x.regs base) (pins.length + 1)) :=
  (program_law pins x hfit haddr).congr_law
    (memoryLaw_installPrefix 4 pins x.mem (x.regs base) hsep)

end Cslib.WordRAM.GuessFrame

end

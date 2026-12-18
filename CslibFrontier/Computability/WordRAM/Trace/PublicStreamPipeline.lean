/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicSlotTape
public import CslibFrontier.Computability.WordRAM.Trace.StreamFinalRead
import all CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import all CslibFrontier.Computability.WordRAM.Trace.SlotInstaller
import all CslibFrontier.Computability.WordRAM.Trace.StreamFinalRead

/-!
# The fixed native installer, writer and final readback run as one program

The three phases use disjoint register banks and share memory. The checked circuit's
physical command wires supply the initial read-only source. The combined native code
accepts and reads the exact reserved private inputs on an accepted public witness.

* `Jobs.Writer.StreamPipeline.clock_le`: the charged clock is linear in the public
  time times the word width, plus one rounded processor chunk.
* `Compiler.PublicCount.observed_pipeline`: the writer verdict and every loaded stream
  bit agree with an accepted physically checked public path.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer.StreamPipeline

/-- The first twelve registers are the command-slot installer's private bank. -/
abbrev installBank : Fin 12 ↪ Fin 40 := Fin.castAddEmb 28

/-- The next twenty-three registers belong to the job stream writer. -/
abbrev writeBank : Fin 23 ↪ Fin 40 :=
  (Fin.castAddEmb 5).trans (Fin.natAddEmb 12)

/-- The final five registers belong to the sequential readback loop. -/
abbrev readBank : Fin 5 ↪ Fin 40 :=
  (Fin.natAddEmb 23).trans (Fin.natAddEmb 12)

/-- Install the command pairs, run the checked writer, and read the final stream in order. -/
def code (dst : Fin 23) : Code .exact 40 :=
  .seq (SlotInstaller.code.rename installBank)
    (.seq ((writeTapeCode dst).rename writeBank) (FinalRead.code.rename readBank))

/-- The number of output bits reserved for readback by the public bounds. -/
abbrev bitCount (w n t : ℕ) : ℕ := processorCount w n t * (n / 8)

/-- Initialize all three disjoint register banks with one shared memory. -/
def initial (w n source stride input base t : ℕ) (m : ℕ → ℕ) : Data 40 :=
  ⟨Fin.append (SlotInstaller.initial source input t stride m).regs
    (Fin.append (initialTape n base input t m).regs
      (FinalRead.initial base (bitCount w n t) m).regs), m⟩

/-- Instruction budget of installation, writing and final readback. -/
def clock (w n t : ℕ) : ℕ :=
  (21 * t + 2) + ((6 * headerWidth n + 23) * t + 6 + (5 * bitCount w n t + 2))

/-- The combined instruction budget is linear in the public time times the word width, plus
one rounded chunk. -/
theorem clock_le (w n t : ℕ) (hwidth : Fits w n.sqrt) :
    clock w n t ≤ (16 * w + 54) * t + 5 * (n / 8) + 10 := by
  have hheader : headerWidth n ≤ w := headerWidth_le_iff.mpr hwidth
  have hbits : bitCount w n t ≤ 2 * (w + 1) * t + n / 8 := by
    unfold bitCount processorCount
    exact Nat.div_mul_le_self _ _
  have hwrite := Nat.mul_le_mul_right t
    (show 6 * headerWidth n + 23 ≤ 6 * w + 23 by omega)
  calc
    clock w n t ≤ (21 * t + 2) + ((6 * w + 23) * t + 6 +
        (5 * (2 * (w + 1) * t + n / 8) + 2)) := by
      unfold clock
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right hwrite 6)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hbits) 2)) _
    _ = _ := by ring

private theorem initial_install (w n source stride input base t : ℕ) (m : ℕ → ℕ) :
    (initial w n source stride input base t m).comap installBank =
      SlotInstaller.initial source input t stride m := by
  ext i : 2
  · simp [initial, installBank, Fin.castAddEmb]
  · rfl

private theorem initial_write (w n source stride input base t : ℕ) (m : ℕ → ℕ) :
    (initial w n source stride input base t m).comap writeBank = initialTape n base input t m := by
  ext i : 2
  · change Fin.append (SlotInstaller.initial source input t stride m).regs
      (Fin.append (initialTape n base input t m).regs
        (FinalRead.initial base (bitCount w n t) m).regs)
      (Fin.natAdd 12 (Fin.castAdd 5 i)) = (initialTape n base input t m).regs i
    rw [Fin.append_right, Fin.append_left]
  · rfl

private theorem initial_read (w n source stride input base t : ℕ) (m : ℕ → ℕ) :
    (initial w n source stride input base t m).comap readBank =
      FinalRead.initial base (bitCount w n t) m := by
  ext i : 2
  · change Fin.append (SlotInstaller.initial source input t stride m).regs
      (Fin.append (initialTape n base input t m).regs
        (FinalRead.initial base (bitCount w n t) m).regs)
      (Fin.natAdd 12 (Fin.natAdd 23 i)) = (FinalRead.initial base (bitCount w n t) m).regs i
    rw [Fin.append_right, Fin.append_right]
  · rfl

private theorem frame {a b : ℕ} (f : Fin a ↪ Fin 40) (g : Fin b ↪ Fin 40)
    (h : ∀ i j, f i ≠ g j) (x : Data 40) (y : Data a) :
    (y.extend f x).comap g = ⟨(x.comap g).regs, y.mem⟩ := by
  ext j : 2
  · exact Function.extend_apply' _ _ _ (fun ⟨i, he⟩ => h i j he)
  · rfl

private theorem install_write (i : Fin 12) (j : Fin 23) : installBank i ≠ writeBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 12 + j.val at hv
  omega

private theorem install_read (i : Fin 12) (j : Fin 5) : installBank i ≠ readBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 12 + (23 + j.val) at hv
  omega

private theorem write_read (i : Fin 23) (j : Fin 5) : writeBank i ≠ readBank j := by
  intro he
  have hv := congrArg Fin.val he
  change 12 + i.val = 12 + (23 + j.val) at hv
  omega

/-- Independently verified installation and writing run as one native program. The final loop
uses exactly five ticks per output bit and two to finish, retaining the verdict and all memory. -/
theorem exec_of_phases (w n source stride input base t : ℕ) (m : ℕ → ℕ) (dst : Fin 23)
    (tape : Data 12) (written : Data 23)
    (hinstall : ExecWithin w SlotInstaller.code (SlotInstaller.initial source input t stride m)
      tape (21 * t + 2))
    (hwrite : ExecWithin w (writeTapeCode dst) (initialTape n base input t tape.mem)
      written ((6 * headerWidth n + 23) * t + 6))
    (hfit : Fits w (base + bitCount w n t)) :
    ∃ result : Data 40,
      ExecWithin w (code dst) (initial w n source stride input base t m) result (clock w n t) ∧
        result.regs (writeBank dst) = written.regs dst ∧ result.mem = written.mem := by
  let x := initial w n source stride input base t m
  let a := tape.extend installBank x
  let b := written.extend writeBank a
  have ha : a.comap writeBank = initialTape n base input t tape.mem := by
    dsimp only [a]
    rw [frame _ _ install_write, initial_write]
    rfl
  have hb : b.comap readBank = FinalRead.initial base (bitCount w n t) written.mem := by
    dsimp only [a, b]
    rw [frame _ _ write_read, frame _ _ install_read, initial_read]
    rfl
  let read := FinalRead.afterReads (bitCount w n t)
    (FinalRead.initial base (bitCount w n t) written.mem)
  let result := read.extend readBank b
  have h₀ : ExecWithin w (SlotInstaller.code.rename installBank) x a (21 * t + 2) :=
    ExecWithin.rename installBank.injective (by rwa [initial_install])
  have h₁ : ExecWithin w ((writeTapeCode dst).rename writeBank) a b
      ((6 * headerWidth n + 23) * t + 6) :=
    ExecWithin.rename writeBank.injective (by rwa [ha])
  have h₂ : ExecWithin w (FinalRead.code.rename readBank) b result (5 * bitCount w n t + 2) :=
    ExecWithin.rename readBank.injective (by
      rw [hb]
      exact (FinalRead.loop_exec w (bitCount w n t)
        (FinalRead.initial base (bitCount w n t) written.mem) rfl rfl rfl hfit).within)
  refine ⟨result, h₀.seq (h₁.seq h₂), ?_, FinalRead.afterReads_mem _ _ _⟩
  have hf := frame readBank writeBank (fun i j => Ne.symm (write_read j i)) b read
  have hw : b.comap writeBank = written := Data.comap_extend writeBank.injective _ _
  simpa only [hw, result, Data.comap_regs] using congrArg (fun x : Data 23 => x.regs dst) hf

end Cslib.WordRAM.RegisterTrace.Jobs.Writer.StreamPipeline

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice Jobs Jobs.Writer PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput

/-- One fixed native code installs the checked circuit's command bits, accepts the decoded
completed jobs, and reads the exact reserved private processor input stream. -/
theorem observed_pipeline (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z)
    (n output input base : ℕ) (m : ℕ → ℕ) (dst : Fin 23) (js : List (List Bool))
    (hn : 4096 ≤ n) (hwidth : Fits w n.sqrt)
    (hsep : commandSource r w t output + t * outputWidth w ≤ input)
    (hsep' : input + 2 * t ≤ base)
    (hfit : Fits w (base + max ((t + 2) * (n / 8) + 1) (StreamPipeline.bitCount w n t)))
    (hbits : ∀ (i : Fin t) (j : Fin 3),
      m (output + (physicalCommandIndex r w t i j).val) =
        (physicalOutputs emit addr sel cmp family alu w p t s advice xs y
          (physicalCommandIndex r w t i j)).toNat)
    (hzero : ∀ a, base ≤ a → m a = 0) (ha : z.accepted n.sqrt = some js) :
    ∃ result : Data 40, ExecWithin w (StreamPipeline.code dst)
      (StreamPipeline.initial w n (commandSource r w t output) (outputWidth w) input base t m)
      result ((16 * w + 54) * t + 5 * (n / 8) + 10) ∧
      result.regs (StreamPipeline.writeBank dst) = 1 ∧
      ∀ i : Fin (StreamPipeline.bitCount w n t),
        result.mem (base + i.val) = (writer w n t js i).toNat ∧
        ∃ loaded : Data 5, Exec w (.op (.load FinalRead.ReadReg.word FinalRead.ReadReg.cursor) :
              Code .exact 5)
            (FinalRead.afterReads i.val (FinalRead.initial base (StreamPipeline.bitCount w n t)
              result.mem)) loaded 1 ∧
          loaded.regs FinalRead.ReadReg.word = (writer w n t js i).toNat := by
  have hthree : Fits w 3 := hwidth.of_le (Nat.le_sqrt.mpr (by omega))
  have hw : w ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Fits 0 3) hthree
  obtain ⟨tape, htape, hlit, hframe⟩ := observed_install emit addr sel cmp family alu
    w p t s advice xs y output input m hthree hsep (hfit.of_le (by omega)) hbits
  have hwriter : Fits w (base + (t + 2) * (n / 8) + 1) := hfit.of_le (by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (le_max_left ..) _)
  obtain ⟨written, hwrite, hyes, hout⟩ := observed_writer emit addr sel cmp family alu
    w p t s advice xs y z hz n base input tape.mem dst js hn hw hsep' hwriter hlit
    (fun a h => (hframe a (Or.inr (hsep'.trans h))).trans (hzero a h)) ha
  obtain ⟨result, hr, hregs, hmem⟩ := StreamPipeline.exec_of_phases w n
    (commandSource r w t output) (outputWidth w) input base t m dst tape written htape hwrite
    (hfit.of_le (Nat.add_le_add_left (le_max_right ..) _))
  refine ⟨result, hr.mono (StreamPipeline.clock_le w n t hwidth), hregs.trans hyes, fun i => ?_⟩
  have hbit : result.mem (base + i.val) = (writer w n t js i).toNat := by
    rw [hmem]
    exact hout i
  have hc : Fits w (base + StreamPipeline.bitCount w n t) :=
    hfit.of_le (Nat.add_le_add_left (le_max_right ..) _)
  obtain ⟨loaded, hload, hval, _⟩ := FinalRead.load_at w base _ result.mem i
    (hc.of_le (by omega)) (hc.of_le (by omega)) (by
      rw [hbit]
      exact hthree.of_le (by cases writer w n t js i <;> decide))
  exact ⟨hbit, loaded, hload, hval.trans hbit⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

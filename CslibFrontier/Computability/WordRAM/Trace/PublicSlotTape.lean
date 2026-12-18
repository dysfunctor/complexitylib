/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicStream
public import CslibFrontier.Computability.WordRAM.Trace.SlotInstaller
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput
import all CslibFrontier.Computability.WordRAM.Trace.SlotInstaller
import CslibFrontier.Computability.WordRAM.Trace.StreamDispatch
import all CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# The native tape installer reads the checked public circuit's command wires

The flat output wire indices have the required constant stride. The installer loads the
three literal command bits at these indices and writes the precise pair used by the
native stream writer, including idle commands.

* `EventOutput.readCommand_pair`: the fixed native decoder agrees on all eight bit patterns.
* `PublicCount.observed_install`: the installed tape exactly matches the checked circuit's output.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Jobs Jobs.Writer Turing.MultiTapeTM

/-- The native installer decodes the trailing event bits exactly as the public circuit does. -/
theorem readCommand_pair (w : ℕ) (row : BitString (outputWidth w)) :
    let bits : BitString 3 := row ∘ Fin.natAdd (probeWidth w)
    SlotInstaller.pair (bits 0).toNat (bits 1).toNat (bits 2).toNat =
      (commandTag (readCommand w row), commandPayload (readCommand w row)) := by
  let bits : BitString 3 := row ∘ Fin.natAdd (probeWidth w)
  change SlotInstaller.pair (bits 0).toNat (bits 1).toNat (bits 2).toNat =
    (commandTag (command (BitString.equivFin 3 bits).val),
      commandPayload (command (BitString.equivFin 3 bits).val))
  have hlist : List.ofFn bits = [bits 0, bits 1, bits 2] := by
    simp [List.ofFn_succ]
  rw [← ofBits_ofFn, hlist]
  cases bits 0 <;> cases bits 1 <;> cases bits 2 <;>
    simp [SlotInstaller.pair, commandTag, commandPayload, command, ofBits, Nat.bit]

/-- If event words are stored in their given row positions, the installer supplies the exact
literal tape of optional commands, including the tag and payload of every idle slot. -/
theorem installed_commandTape (w t src dst : ℕ) (events : Fin t → BitString (outputWidth w))
    (m : ℕ → ℕ) (hsep : src + t * outputWidth w ≤ dst)
    (hsrc : ∀ (i : Fin t) (j : Fin 3),
      m (src + i.val * outputWidth w + j.val) =
        (events i (Fin.natAdd (probeWidth w) j)).toNat) :
    let commands := List.ofFn fun i => readCommand w (events i)
    let out := SlotInstaller.afterSlots t (SlotInstaller.initial src dst t (outputWidth w) m)
    ∀ j < 2 * t, out.mem (dst + j) = (commandTape commands)[j]?.getD 0 := by
  let commands := List.ofFn fun i => readCommand w (events i)
  let out := SlotInstaller.afterSlots t (SlotInstaller.initial src dst t (outputWidth w) m)
  change ∀ j < 2 * t, out.mem (dst + j) = (commandTape commands)[j]?.getD 0
  intro j hj
  let i : Fin t := ⟨j / 2, by omega⟩
  have hi : i.val < commands.length := by simp [commands]
  have hhead : commands[i.val] = readCommand w (events i) := List.getElem_ofFn hi
  obtain ⟨hma, hmb⟩ := commandTape_pair commands i.val hi
  have hstep : 3 ≤ outputWidth w := by unfold outputWidth; omega
  have h := SlotInstaller.mem_pair src dst t (outputWidth w) m hstep hsep i
  dsimp only at h
  have h₀ : m (src + i.val * outputWidth w) =
      (events i (Fin.natAdd (probeWidth w) 0)).toNat := hsrc i 0
  have h₁ : m (src + i.val * outputWidth w + 1) =
      (events i (Fin.natAdd (probeWidth w) 1)).toNat := hsrc i 1
  have h₂ : m (src + i.val * outputWidth w + 2) =
      (events i (Fin.natAdd (probeWidth w) 2)).toNat := hsrc i 2
  have hp := readCommand_pair w (events i)
  dsimp only [Function.comp_def] at hp
  rw [h₀, h₁, h₂, hp] at h
  have he : j = 2 * i.val ∨ j = 2 * i.val + 1 := by
    dsimp [i]
    omega
  rcases he with he | he
  · rw [he, hma, hhead]
    exact h.1
  · rw [he, hmb, hhead, ← Nat.add_assoc]
    exact h.2

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice Jobs Jobs.Writer PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput

/-- Address of the first command bit in a memory image laid out in flat physical wire order. -/
def commandSource (r w t output : ℕ) : ℕ :=
  output + (t * ((r + 2) * 1) + probeWidth w)

/-- On the original physical command wires, the fixed native installer supplies the tape
required by the public writer. This step preserves all addresses outside that tape. -/
theorem observed_install (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (output input : ℕ) (m : ℕ → ℕ)
    (hthree : Fits w 3) (hsep : commandSource r w t output + t * outputWidth w ≤ input)
    (hfit : Fits w (input + 2 * t))
    (hbits : ∀ (i : Fin t) (j : Fin 3),
      m (output + (physicalCommandIndex r w t i j).val) =
        (physicalOutputs emit addr sel cmp family alu w p t s advice xs y
          (physicalCommandIndex r w t i j)).toNat) :
    ∃ result : Data 12, ExecWithin w SlotInstaller.code
      (SlotInstaller.initial (commandSource r w t output) input t (outputWidth w) m)
      result (21 * t + 2) ∧
      (∀ j < 2 * t, result.mem (input + j) =
        (commandTape (physicalSlots emit addr sel cmp family alu w p t s advice xs y))[j]?.getD 0)
      ∧ ∀ a, a < input ∨ input + 2 * t ≤ a → result.mem a = m a := by
  let source := commandSource r w t output
  let result := SlotInstaller.afterSlots t (SlotInstaller.initial source input t (outputWidth w) m)
  have hstride : 3 ≤ outputWidth w := by unfold outputWidth; omega
  refine ⟨result, SlotInstaller.loop_exec w t
    (SlotInstaller.initial source input t (outputWidth w) m) rfl rfl rfl hthree hstride
    (hfit.of_le (hsep.trans (Nat.le_add_right ..))) hfit, ?_, fun a ha =>
      SlotInstaller.mem_outside source input t (outputWidth w) m a ha⟩
  rw [physicalSlots_eq_events]
  apply EventOutput.installed_commandTape w t source input _ m hsep
  intro i j
  rw [physicalEvents_command]
  simpa only [physicalCommandIndex_val, source, commandSource, Nat.add_assoc] using hbits i j

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

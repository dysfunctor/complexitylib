/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicCount
public import CslibFrontier.Computability.WordRAM.Trace.StreamTapeCorrect
import all CslibFrontier.Computability.WordRAM.Trace.PublicCount
import all CslibFrontier.Computability.WordRAM.Trace.BinaryJobs

/-!
# The native stream writer consumes the physically emitted public slots

Every tick's job bus determines one optional command. Retaining idle slots gives a
fixed-width command tape. An accepted physical witness gives exactly the commands
consumed by the initialized native writer, which fills the reserved readback addresses.

* `physicalCommandIndex_val`: addresses of the command bits on the flat physical bus.
* `physicalSlots` and `observed_commands_of_slots`: the fixed-width source tape for a witness.
* `observed_writer`: the exact native writer on that tape, with its charged clock and output bits.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice Jobs Jobs.Writer PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput

/-- Evaluation of the complete checked public clock, in its physical output wire ordering. -/
def physicalOutputs (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    BitString (t * ((r + 2) * 1) + t * outputWidth w + 1) :=
  let k := busWidth r w s.pc t
  let start := initialRow k s
  let x := Fin.append (Fin.append (packedRow start) y) (slotBits xs)
  let out := EventOutput.checkMemory advice
    (EventOutput.circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p)
  out.eval interpretation x

/-- Rows of actual physical event output wires, after the public state check prefix. -/
def physicalEvents (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    Fin t → BitString (outputWidth w) :=
  BitString.block (physicalOutputs emit addr sel cmp family alu w p t s advice xs y ∘
    Fin.castSucc ∘ Fin.natAdd (t * ((r + 2) * 1)))

/-- Physical wire indices of the three command bits start just after the first raw probe. -/
def physicalCommandIndex (r w t : ℕ) (i : Fin t) (j : Fin 3) :
    Fin (t * ((r + 2) * 1) + t * outputWidth w + 1) :=
  Fin.castSucc (Fin.natAdd (t * ((r + 2) * 1))
    (finProdFinEquiv (i, Fin.natAdd (probeWidth w) j)))

/-- The actual bit indices have the constant event-row stride used by the native installer. -/
theorem physicalCommandIndex_val (r w t : ℕ) (i : Fin t) (j : Fin 3) :
    (physicalCommandIndex r w t i j).val =
      (t * ((r + 2) * 1) + probeWidth w) + i.val * outputWidth w + j.val := by
  simp only [physicalCommandIndex, Fin.val_castSucc, Fin.val_natAdd, finProdFinEquiv_apply_val,
    Nat.mul_comm (outputWidth w)]
  omega

/-- Read one optional job command per tick from the circuit's physical event outputs. -/
def physicalSlots (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) : List (Option Command) :=
  List.ofFn fun i =>
    readCommand w (physicalEvents emit addr sel cmp family alu w p t s advice xs y i)

/-- Each optional command comes from the corresponding physical event output row. -/
theorem physicalSlots_eq_events (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    physicalSlots emit addr sel cmp family alu w p t s advice xs y =
      List.ofFn fun i =>
        readCommand w (physicalEvents emit addr sel cmp family alu w p t s advice xs y i) := by
  unfold physicalSlots
  rfl

/-- The wire index connects each decoded bit to the flat physical output bus. -/
theorem physicalEvents_command (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (i : Fin t) (j : Fin 3) :
    (physicalEvents emit addr sel cmp family alu w p t s advice xs y i
      (Fin.natAdd (probeWidth w) j)) =
      physicalOutputs emit addr sel cmp family alu w p t s advice xs y
        (physicalCommandIndex r w t i j) := by
  unfold physicalEvents physicalCommandIndex
  rfl

/-- Idle slots are retained so the physical command tape has a fixed size. -/
theorem physicalSlots_length (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    (physicalSlots emit addr sel cmp family alu w p t s advice xs y).length = t :=
  List.length_ofFn

private theorem commands_of_list {w t : ℕ} (events : Fin t → BitString (outputWidth w)) :
    commands events = (List.ofFn (readCommand w ∘ events)).filterMap id := by
  simp only [commands, List.filterMap_eq_flatMap_toList, List.flatMap_def, List.map_ofFn,
    Function.comp_def, id_eq]

/-- The observed path's commands are exactly the non-idle entries of the fixed physical tape. -/
theorem observed_commands_of_slots (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z) :
    z.commands = (physicalSlots emit addr sel cmp family alu w p t s advice xs y).filterMap id := by
  unfold observed at hz
  dsimp only at hz
  split at hz
  · split at hz
    · generalize readRow (terminalRow (initialRow (busWidth r w s.pc t) s)
        (rowBits r (busWidth r w s.pc t) t y)) = result at hz
      cases result with
      | none => contradiction
      | some result =>
        simp only [Option.map_some, Option.some.injEq] at hz
        subst z
        exact commands_of_list _
    · contradiction
  · contradiction

/-- Given the literal public command tape of an accepted circuit witness, the one fixed native
writer accepts within its linear clock and fills the reserved readback cells. -/
theorem observed_writer (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z)
    (n base input : ℕ) (m : ℕ → ℕ) (dst : Fin 23) (js : List (List Bool))
    (hn : 4096 ≤ n) (hw : w ≠ 0) (hsep : input + 2 * t ≤ base)
    (hfit : Fits w (base + (t + 2) * (n / 8) + 1))
    (hmem : ∀ j < 2 * t, m (input + j) =
      (commandTape (physicalSlots emit addr sel cmp family alu w p t s advice xs y))[j]?.getD 0)
    (hzero : ∀ a, base ≤ a → m a = 0) (ha : z.accepted n.sqrt = some js) :
    ∃ result : Data 23, ExecWithin w (writeTapeCode dst) (initialTape n base input t m) result
      ((6 * headerWidth n + 23) * t + 6) ∧ result.regs dst = 1 ∧
      ∀ i : Fin (processorCount w n t * (n / 8)),
        result.mem (base + i.val) = (writer w n t js i).toNat := by
  let slots := physicalSlots emit addr sel cmp family alu w p t s advice xs y
  have hlen : slots.length = t :=
    physicalSlots_length emit addr sel cmp family alu w p t s advice xs y
  have hd : Jobs.decode n.sqrt z.commands = some js := by
    unfold JobPath.accepted at ha
    split at ha
    · exact ha
    · contradiction
  rw [observed_commands_of_slots emit addr sel cmp family alu w p t s advice xs y z hz] at hd
  have h := writeTapeCode_readback w n base input slots m dst js hn hw
    (by simpa only [hlen] using hsep) (by simpa only [hlen] using hfit)
    (by simpa only [hlen] using hmem) hzero hd
  rw [hlen] at h
  exact h

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

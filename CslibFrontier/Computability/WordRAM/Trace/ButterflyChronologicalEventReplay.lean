/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalCommand
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalProbe

/-!
# Native chronological event replay

The raw event consists of a memory probe and a three-bit job command. One
read-only native verifier checks both parts of the actual terminal event from
the predecessor status and the computed action packet.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay

open Layers Clock

/-- Check the memory probe and job command on their disjoint register banks. -/
def code : Code .exact 42 :=
  BucketLaunch.both Probe.Verify.code Command.code Probe.Verify.verdict Command.verdict

/-- Final verdict for the complete chronological event. -/
abbrev verdict : Fin 42 := Fin.natAdd 26 Command.verdict

/-- The expected event is formed from the predecessor and datapath's result. -/
def initial (w atProbe status : ℕ) (packet : PublicControl.Packet)
    (mem : ℕ → ℕ) : Data 42 :=
  BucketLaunch.pair (Probe.Verify.initial w atProbe status packet mem)
    (Command.initial (atProbe + EventOutput.probeWidth w) status packet.mode mem)

/-- Initializing the two verifier banks retains their shared memory. -/
@[simp] theorem initial_mem (w atProbe status : ℕ) (packet : PublicControl.Packet)
    (mem : ℕ → ℕ) : (initial w atProbe status packet mem).mem = mem := by
  rw [initial, BucketLaunch.pair, Probe.Verify.initial_mem]

/-- The full event equality of `Clock.native` on the actual occupied terminal row.
The program reads only that row and preserves all memory. -/
theorem physical_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks status : ℕ) (packet : PublicControl.Packet) (mem : ℕ → ℕ)
    (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let exit := Butterfly.selected mask v.1 out
    let tick : BitString (tickWidth r k w) := fun b =>
      exit (.inl (Fin.last ((h + low) * (h + low)), o, Fin.castAdd (memoryWidth h low w) b))
    let probeAt := L.current o.val + ((r + 2) * k + (w + 1))
    Fits m (2 ^ w) → Fits m 13 → Fits m (probeAt + EventOutput.outputWidth w) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin m code (initial w probeAt status packet mem) y
          (16 * EventOutput.probeWidth w + 66) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ List.ofFn (eventPart tick) =
          EventOutput.format w status packet) := by
  intro L P mask exit tick probeAt wide constants room ho
  have probeRoom : Fits m (probeAt + EventOutput.probeWidth w) :=
    room.of_le (Nat.add_le_add_left (Nat.le_add_right ..) _)
  have commandRoom : Fits m (probeAt + EventOutput.probeWidth w + 3) := by
    simpa only [Nat.add_assoc, EventOutput.outputWidth] using room
  obtain ⟨a, ha, hma, hba, hva⟩ :=
    Probe.Verify.physical_exec (base := base) v o fixedAt pre ticks status packet mem out
      wide probeRoom ho
  obtain ⟨b, hb, hmb, hbb, hvb⟩ :=
    Command.physical_exec (base := base) v o fixedAt pre ticks status packet mem out
      constants (by simpa only [probeAt, Nat.add_assoc] using commandRoom) ho
  have ha' : ExecWithin m Probe.Verify.code (Probe.Verify.initial w probeAt status packet mem) a
      (16 * EventOutput.probeWidth w + 15) := ha
  have hb' : ExecWithin m Command.code
      (Command.initial (probeAt + EventOutput.probeWidth w) status packet.mode mem) b 50 := by
    simpa only [probeAt, Nat.add_assoc] using hb
  have hInitA := Probe.Verify.initial_mem w probeAt status packet mem
  have hInitB := Command.initial_mem (probeAt + EventOutput.probeWidth w) status packet.mode mem
  obtain ⟨y, hy, hm, hbit, hv⟩ := BucketLaunch.both_exec Probe.Verify.verdict Command.verdict
    (wide.of_le (Nat.two_pow_pos w)) ha' hb' (hInitB.trans hInitA.symm)
    (hma.trans hInitA.symm) (hmb.trans hInitB.symm) hba hbb
  refine ⟨y, hy.mono (by omega), hm.trans hInitA, hbit, ?_⟩
  refine hv.trans ((and_congr hva hvb).trans ?_)
  constructor
  · rintro ⟨hProbe, hCommand⟩
    exact (List.take_append_drop (EventOutput.probeWidth w) (List.ofFn (eventPart tick))).symm.trans
      ((congrArg₂ List.append hProbe hCommand).trans (List.take_append_drop ..))
  · rintro h
    exact ⟨congrArg (List.take (EventOutput.probeWidth w)) h,
      congrArg (List.drop (EventOutput.probeWidth w)) h⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay

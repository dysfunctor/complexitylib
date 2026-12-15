/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceDispatch
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorOccurrenceSchedule
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshJob

/-!
# The actual native shrinking and refresh actors of a mixed terminal history

The dispatcher combines the schedule's shrinking actor with the fixed
refresh code and selects the branch for the row's physical map. Each
branch retains the same exact scalar numbers and the same shared exponent
bank, regardless of the port table or shrinking shape of the next row.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay

open Cslib.RotationMap in
/-- One selected restored port uses the fixed native refresh accumulator. -/
@[expose] def refreshActor (probes columns extra : ℕ) :
    Actor (NativeRefreshJob.admitRegs probes columns + (NativeRefreshJob.scanRegs extra + 7)) :=
  ⟨NativeRefreshJob.code probes columns extra, NativeRefreshJob.verdict probes columns extra⟩

/-- The mixed schedule's row interpreter dispatches the two real native accumulator codes. -/
def mixedActor (probes columns extra : ℕ) :=
  Dispatch.actor shrinkActor (refreshActor probes columns extra)

end Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay

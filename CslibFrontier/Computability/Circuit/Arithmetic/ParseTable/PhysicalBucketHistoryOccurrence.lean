/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHistoryInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyWeightedBlock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage

/-!
# Weighted bucket ports at the recursive terminal addresses

For an original vertex in the first shrinking fiber, follow its four numbered
half-wire keys through a supplied later record transfer. The shared terminal
tape supplies the exact bits at those addresses. The same request length
bound applies using the record count and maximum field width.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput PortRefresh
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch Turing.MultiTapeTM

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)

variable {W : Type} {final : RecordFamily W}
  (sourceRecords : RecordFamily (NumberedPosition n (shrinkBits j r)))
  {place : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → W}
  (later : RecordTransfer (step.terminalRecords sourceRecords) final place)
  (terminal : W) (owner : place v = terminal)
  (u : {u // step.place u = v})

/-- The four numbered original half-slots in the weighted verifier port order. -/
def bucketHalfSlot {degree : ℕ} (departure arrival : Bool → Fin degree) :
    Fin 4 → Fin degree ⊕ Fin degree :=
  ![.inl (departure false), .inl (departure true), .inr (arrival false), .inr (arrival true)]

private theorem castSlice_read {extent a b : ℕ} (slice : Slice extent a) (h : a = b)
    (history : BitString extent) :
    (h ▸ slice : Slice extent b).read history = (h ▸ slice.read history : BitString b) := by
  cases h
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

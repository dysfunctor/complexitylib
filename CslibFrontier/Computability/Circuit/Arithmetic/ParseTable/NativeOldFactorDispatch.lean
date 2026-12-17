/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketScalar
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyNumbering
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock

/-! # The fixed conjunction machine for original butterfly factors -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

open Turing Turing.MultiTapeTM Universal

/-- A false tag runs the original bucket verifier and a true tag runs the relay verifier. -/
abbrev TaggedRequest := Bool × List Bool

/-- The batch carries one public simulation clock and requests in owner order. -/
@[expose] def batchEncoding : (ℕ × List TaggedRequest) ↪ List Bool :=
  encProd encUnary (encList (encProd encBool encBits))

/-- An original factor accepts exactly when its native output is the encoding of one. -/
def requestAccepts (bucket relay : Desc) (clock : ℕ) (request : TaggedRequest) : Bool :=
  decide (runWord (if request.1 then relay else bucket) request.2 clock = some (encNat 1))

/-- Run the same clocked dispatcher on each requested original factor and conjoin its results. -/
def batchAccepts (bucket relay : Desc) (batch : ℕ × List TaggedRequest) : Bool :=
  batch.2.all (requestAccepts bucket relay batch.1)

private theorem computableInPolyTime_requestAccepts (bucket relay : Desc) :
    ComputableInPolyTime (fun p : ℕ × TaggedRequest => requestAccepts bucket relay p.1 p.2)
      (encProd encUnary (encProd encBool encBits)) encBool := by
  let tag := encProd encBool encBits
  have hrequest := ComputableInPolyTime.snd encUnary tag
  have hclock := ComputableInPolyTime.fst encUnary tag
  have hdesc : ComputableInPolyTime
      (fun p : ℕ × TaggedRequest => if p.2.1 then relay else bucket) _ eDesc :=
    ComputableInPolyTime.ite hrequest.fst' (ComputableInPolyTime.const relay)
      (ComputableInPolyTime.const bucket)
  exact (computableInPolyTime_runWord hdesc hrequest.snd' hclock).decide_eq'
    (ComputableInPolyTime.const (some (encNat 1)))

private theorem computableInPolyTime_batchAccepts (bucket relay : Desc) :
    ComputableInPolyTime (batchAccepts bucket relay) batchEncoding encBool :=
  ComputableInPolyTime.allWith (computableInPolyTime_requestAccepts bucket relay)
    (ComputableInPolyTime.fst ..) (ComputableInPolyTime.snd ..)

/-- The dispatcher compares the result of the actual halted original machine. -/
theorem requestAccepts_eq {tapes : ℕ} {Q : Type} [Fintype Q] (e : Q ↪ ℕ)
    (tm : MultiTapeTM tapes Bool Q) (bucket relay : Desc) (clock : ℕ) (request : TaggedRequest)
    (tag : (if request.1 then relay else bucket) = desc e eBit tm)
    (halt : (tm.runFrom (tm.initCfg request.2) clock).Halted) :
    requestAccepts bucket relay clock request =
      decide ((tm.runFrom (tm.initCfg request.2) clock).output = encNat 1) := by
  unfold requestAccepts
  rw [tag, runWord_desc_of_halted e tm halt (le_refl _)]
  simp only [Option.some.injEq]

section Prepared

open WordRAM WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch SixPartyLayout.NativeMotifInput ShrinkVertexStep
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked (program BorderBucketBounds)

variable {h d low t k w : ℕ} {K W E : Type} [Field K]
  (hh : 2 ≤ h) (hd : 2 ≤ d)
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
  (cover : advice.length + t ≤ 2 ^ (h + low))
  (start : RowAdjacency.Row 115 k)
  {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition h h → W} {records : RecordFamily W}

variable (eval : PreparedContraction (paddedButterflyPhysicalNetwork hh hd
    (Clock.literals h low t advice) (Clock.length_literals advice cover) cmp control alu
    (Memory.ordinary program) start (fun a => (BucketTerminal.haltOne a : K)))
    M place records.Address)
  (ports : OriginalPortRecords eval) (v : W) (hidden : eval.Hidden v)
  (edgeBits : (e : E) → BitString (M.width e))
  {count : ℕ} (order : records.Address v ≃ Fin count)

end Prepared

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

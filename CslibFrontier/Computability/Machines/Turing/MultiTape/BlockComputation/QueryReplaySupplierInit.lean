/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayCheckedGate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayAssignments
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayLoad
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadPort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadRow
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.WidthSpace
import CslibFrontier.Tactic.Space

/-!
# Native initialization of the checked local gate supplier

Initialization reads the previous/provider labels from the actual interpolation counter,
computes the schedule's provider map, input origin and expected head directions, and checks all
labels. Rejection retains an actual label word for paid FAIL output. Acceptance loads the
assembled windows into the original-input replay kernel.

`Turing.MultiTapePTM.BlockComputation.QueryReplay.Supplier.prepareWords` takes the label words
explicitly, for callers that keep them in a table rather than an interpolation counter;
`Turing.MultiTapePTM.BlockComputation.QueryReplay.Supplier.prepare` reads them from the counter
and calls it.

The input length is supplied as binary metadata; the caller must obtain it from the existing
original-input length scanner. The interval address is local: source/horizon handling and
implicit tree-path navigation are separate caller operations.

`Args` names the seven binary input/counter registers and `WordArgs` pairs the four metadata
registers with explicit `Assignments.Words`. Their structure encodings retain the original
field order and framing.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Supplier

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Input length, block width, schedule, interval, assignment limit/counter and padded stride. -/
structure Args where
  /-- Original input length. -/
  inputLength : ℕ
  /-- Simulation block width. -/
  blockWidth : ℕ
  /-- Enumerated schedule number. -/
  schedule : ℕ
  /-- Interval being evaluated. -/
  interval : ℕ
  /-- Assignment limit whose binary storage pays for the padded source word. -/
  limit : ℕ
  /-- Current binary interpolation assignment. -/
  counter : ℕ
  /-- Padded number of bits between consecutive child labels. -/
  stride : ℕ

/-- Binary input length, block width, schedule, interval, assignment limit, counter and stride,
in that order; the first six fields are framed. -/
enc_structure encArgs : Args where
  inputLength : encNat, blockWidth : encNat, schedule : encNat, interval : encNat,
  limit : encNat, counter : encNat, stride : encNat

/-- Input length, block width, schedule, interval, and the previous and provider label words. -/
structure WordArgs (k : ℕ) where
  /-- Original input length. -/
  inputLength : ℕ
  /-- Simulation block width. -/
  blockWidth : ℕ
  /-- Enumerated schedule number. -/
  schedule : ℕ
  /-- Interval being evaluated. -/
  interval : ℕ
  /-- Previous control label and work-tape provider label words. -/
  words : Assignments.Words k

noncomputable section

variable {k : ℕ}

/-- Binary input length, block width, schedule, interval and explicit label words, in that order;
the first four fields are framed. -/
enc_structure encWordArgs : WordArgs k where
  inputLength : encNat, blockWidth : encNat, schedule : encNat, interval : encNat,
  words : (Assignments.encWords (k := k))

end

variable {k s : ℕ} {Q : Type} [Finite Q]

/-- Initialize a total checked supplier from schedule data and explicit label words: the
previous interval's label and the labels of the window providers. -/
@[expose] noncomputable def prepareWords (e : Q ≃ Fin s) : WordArgs k → CheckedGate.State k Q :=
  fun { inputLength := N, blockWidth := b, schedule := σ, interval := i, words } =>
    let ports := ScheduleRead.providerMap k (σ, i)
    match Providers.Labels.combine e ⟨b, ports, words.previous, words.providers⟩ with
    | none => .inl words.previous
    | some raw =>
      let (positive, negative) := ScheduleRead.origin k 0 (σ, i)
      .inr ⟨⟨positive, negative, ScheduleRead.fullrow k (σ, i)⟩,
        Load.load ⟨N, b, ⟨positive, negative⟩, raw⟩⟩

/-- Initialize a total checked supplier from actual assignment and schedule data: the label words
are read from the assignment counter. -/
@[expose] noncomputable def prepare (e : Q ≃ Fin s) : Args → CheckedGate.State k Q :=
  fun { inputLength, blockWidth, schedule, interval, limit, counter, stride } =>
    prepareWords e
      { inputLength, blockWidth, schedule, interval
        words := Assignments.labels k
          { limit, counter, stride, width := Encoding.width k s blockWidth } }

open scoped Assignments Providers.Labels Gate Load in
/-- All preparation work from explicit label words uses native space linear in the binary
metadata and the words. Original input symbols remain on the query input, outside this state. -/
theorem prepareWords_inSpace (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (prepareWords (k := k) e) encWordArgs CheckedGate.encState
      (fun a => (encWordArgs a).length) := by
  let E := encWordArgs (k := k)
  let empty : RawResult k Q := (none, fun _ => 0, .empty, fun _ => [])
  have := ScheduleRead.providerMap_inSpace k
  have := Providers.Labels.combine_inSpace (k := k) e
  have := ScheduleRead.origin_inSpace k 0
  have := ScheduleRead.fullrow_inSpace k
  have := Load.load_inSpace (k := k) (Q := Q)
  refine (by space : ComputableInSpaceWithOutput (fun a : WordArgs k =>
      let comb := Providers.Labels.combine e ⟨a.blockWidth,
        ScheduleRead.providerMap k (a.schedule, a.interval), a.words.previous, a.words.providers⟩
      let orig := ScheduleRead.origin k 0 (a.schedule, a.interval)
      if comb.isSome then
        (Sum.inr ⟨⟨orig.1, orig.2, ScheduleRead.fullrow k (a.schedule, a.interval)⟩,
          Load.load ⟨a.inputLength, a.blockWidth, ⟨orig.1, orig.2⟩, comb.getD empty⟩⟩ :
            CheckedGate.State k Q)
      else Sum.inl a.words.previous) E
      (encSum encBits (Gate.encState (k := k) (Q := Q))) fun a => (E a).length).of_enc_eq ?_
  rintro ⟨N, b, σ, i, words⟩
  cases hc : Providers.Labels.combine e ⟨b, ScheduleRead.providerMap k (σ, i), words.previous,
      words.providers⟩ <;>
    simp [prepareWords, hc, CheckedGate.encState]

open scoped Assignments in
/-- All preparation work uses native space linear in actual binary metadata and assignment
storage. Original input symbols remain on the query input, outside this state. -/
theorem prepare_inSpace (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (prepare (k := k) e) encArgs CheckedGate.encState
      (fun a => (encArgs a).length) := by
  have := Assignments.labels_inSpace k
  have := Encoding.width_inSpace k s
  have := prepareWords_inSpace (k := k) e
  space [prepare]

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Supplier

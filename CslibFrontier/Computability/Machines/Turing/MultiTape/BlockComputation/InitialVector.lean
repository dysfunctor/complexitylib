/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.InitialChunk
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.NativeEncode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.OfFn

/-!
# Paid native initial-source vectors

A runtime vector length is paid by the actual binary interpolation limit. The implementation
returns at most one coordinate per stored limit bit, so malformed capacity metadata shortens
its result rather than allocating the numeric magnitude of a binary length. Each coordinate
reads only the fixed initial-control prefix.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.InitialVector

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput
open scoped InitialChunk

variable {k s : ℕ} {Q : Type}

/-- Actual binary capacity, requested chunk width and requested vector length. -/
structure Args where
  /-- Actual binary assignment capacity paying for the returned vector length. -/
  limit : ℕ
  /-- Requested chunk width in bits. -/
  chunkWidth : ℕ
  /-- Requested vector length (number of packed chunks). -/
  length : ℕ
  deriving @[expose] DecidableEq

/-- Binary encoding of `(limit, (chunkWidth, length))`: all three runtime registers are encoded
as framed binary naturals (`encNat`). -/
enc_structure encArgs : Args where
  limit : encNat, chunkWidth : encNat, length : encNat

/-- Initial chunks indexed by an already paid source-word prefix. -/
@[expose] def values (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (a : Args) : List ℕ :=
  ((Encoding.NativeEncode.word a.limit 0).take a.length).mapIdx
    fun j _ => InitialChunk.chunk M e ⟨a.chunkWidth, j⟩

/-- The returned vector cannot exceed either its requested length or actual capacity. -/
theorem length_values (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (limit m r : ℕ) :
    (values M e ⟨limit, m, r⟩).length = min r limit.size := by
  simp only [values, List.length_mapIdx, List.length_take, Encoding.NativeEncode.word,
    List.length_ofFn]

/-- Stored slices agree with an indexed vector of their actual, possibly truncated length. -/
theorem values_eq_ofFn (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (limit m r : ℕ) :
    values M e ⟨limit, m, r⟩ =
      List.ofFn (fun j : Fin (min r limit.size) => InitialChunk.chunk M e ⟨m, j⟩) := by
  apply List.ext_getElem
  · simp only [length_values, List.length_ofFn]
  · intro i hi hi'
    simp only [values, List.getElem_mapIdx, List.getElem_ofFn]

/-- Source coordinates have bounded encoded size independently of runtime chunk metadata. -/
theorem length_chunk_le (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (m j : ℕ) :
    (encNat (InitialChunk.chunk M e ⟨m, j⟩)).length ≤ (InitialChunk.headerWord M e).length := by
  refine (length_encNat_ofBits_le
    (((InitialChunk.headerWord M e).drop (j * m)).take m)).trans ?_
  simp only [List.length_take, List.length_drop]
  omega

/-- Loop state for incremental initial-vector construction: chunk width, next index, and prefix. -/
private structure BuildState where
  /-- Requested chunk width in bits. -/
  chunkWidth : ℕ
  /-- Next chunk index to append. -/
  index : ℕ
  /-- Prefix of packed initial chunks built so far. -/
  out : List ℕ

private instance : Inhabited BuildState := ⟨⟨0, 0, []⟩⟩

/-- Encoding of `BuildState`, encoding `(chunkWidth, index, out)` in field order as
`encProd encNat (encProd encNat (encList encNat))`. -/
private enc_structure encBuildState : BuildState where
  chunkWidth : encNat,
  index : encNat,
  out : (encList encNat)

private def buildStep (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (st : BuildState) : BuildState :=
  ⟨st.chunkWidth, st.index + 1, st.out ++ [InitialChunk.chunk M e ⟨st.chunkWidth, st.index⟩]⟩

private theorem iterate_buildStep (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (m n : ℕ) :
    (buildStep M e)^[n] ⟨m, 0, []⟩ =
      ⟨m, n, List.ofFn (fun j : Fin n => InitialChunk.chunk M e ⟨m, j⟩)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [buildStep]
    rw [List.ofFn_succ_last]
    rfl

private theorem buildStep_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (buildStep M e) encBuildState encBuildState
      (fun a => (encBuildState a).length) := by
  have := InitialChunk.chunk_inSpace M e
  space [buildStep]

/-- Initial vector construction is native and linear in actual binary capacity storage.
The constant may depend on the fixed machine/control prefix, never on runtime lengths. -/
theorem values_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (values M e) encArgs (encList encNat)
      (fun a => (encArgs a).length) := by
  let H := (InitialChunk.headerWord M e).length
  have hn : ComputableInSpaceWithOutput (fun a : Args => min a.length a.limit.size) encArgs encNat
      fun a => (encArgs a).length := by space
  have hinit : ComputableInSpaceWithOutput (fun a : Args => (⟨a.chunkWidth, 0, []⟩ : BuildState))
      encArgs encBuildState fun a => (encArgs a).length := by space
  have hstates (a : Args) (i : ℕ) (hi : i ≤ min a.length a.limit.size) :
      (encBuildState ((buildStep M e)^[i] ⟨a.chunkWidth, 0, []⟩)).length ≤
        8 * (H + 2) * ((encArgs a).length + 1) := by
    rw [iterate_buildStep]
    have hout := length_encList_le encNat
      (List.ofFn (fun j : Fin i => InitialChunk.chunk M e ⟨a.chunkWidth, j⟩))
      (b := H) (fun value hv => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        exact length_chunk_le M e _ _)
    have hj := length_encNat_le_self i
    have hpaid : i ≤ (encNat a.limit).length := by grind [length_encNat_eq_size]
    simp only [encBuildState_apply, encArgs_apply, encArgsFields, length_encProd,
      List.length_ofFn] at *
    nlinarith
  have hrun := ComputableInSpaceWithOutput.iterate
    (n := fun a : Args => min a.length a.limit.size)
    (init := fun a : Args => (⟨a.chunkWidth, 0, []⟩ : BuildState)) (step := buildStep M e)
    hn hinit (buildStep_inSpace M e) hstates hstates
  refine (encBuildState_out_budget hrun).weaken
    (.of_le_linear (100 * (H + 2)) (100 * (H + 2)) fun a => by
      have hpaid : min a.length a.limit.size ≤ (encNat a.limit).length := by
        simpa only [length_encNat_eq_size] using Nat.min_le_right a.length a.limit.size
      have hc := (length_encNat_le_self (min a.length a.limit.size)).trans hpaid
      simp only [encArgs_apply, encArgsFields, length_encProd] at *
      nlinarith) |>.of_enc_eq ?_
  rintro ⟨limit, m, r⟩
  rw [iterate_buildStep, values_eq_ofFn]

end Turing.MultiTapePTM.BlockComputation.InitialVector

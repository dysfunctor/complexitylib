/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
public import CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import all CslibFrontier.Computability.WordRAM.Trace.CheckerSlots
import all CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
import all CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching
import Mathlib.Data.List.OfFn

/-!
# Physical checker endpoints in the canonical template

The physical coordinate of each port in the emitted pair tape is exactly the
slot of that raw incidence in the signed checker template. This compares the
computed coordinates directly to the pinned word layout.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

private theorem map_splitLengths {α β : Type} (f : α → β) (ls : List ℕ) (xs : List α) :
    (ls.splitLengths xs).map (List.map f) = ls.splitLengths (xs.map f) := by
  induction ls generalizing xs with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.splitLengths_cons, List.map_cons, List.map_take, List.map_drop, ih]

/-- Evaluating every pinned checker template gives the original packing of its evaluated records. -/
theorem checkerWords_eval {α : Type} (program : Desc) (width : ℕ)
    (records : List (Kind × (Fin 3 → α))) (label : α → Bool) :
    (checkerWords program width records).map (List.map (Sum.elim id label)) =
      (vertexBatches width (labelledChecks records label)).map (vertexWord program width) := by
  let f (v : Kind × (Fin 3 → α)) :=
    VertexCheck.ofTable (vertexTable v.1.test) (label ∘ v.2)
  have h :
      vertexBatches width (labelledChecks records label) =
        (vertexBatches width records).map (List.map f) := by
    unfold labelledChecks vertexBatches
    rw [List.length_map, map_splitLengths]
  rw [checkerWords, List.map_map, h, List.map_map]
  apply List.map_congr_left
  intro r _
  exact checkerSlots_eval program width r label

private theorem slot_map {α β : Type} (words : List (List α)) (f : α → β) (p q : ℕ) :
    (((words.map (List.map f))[p]?).bind (fun word => word[q]?)) =
      (((words[p]?).bind (fun word => word[q]?)).map f) := by
  rw [List.getElem?_map]
  cases words[p]? <;> simp [List.getElem?_map]

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs Jobs.CheckerPins
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

variable {inputs outputs : ℕ} (c : Circuit signature inputs outputs)

/-- Each physical slot computed by the native pin and endpoint routines is the named raw
incidence in the actual canonical checker template. -/
theorem checkerWords_incidence (program : Desc) (width gateSource tagBase : ℕ)
    (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ width)
    (v : Fin (TagTape.circuitLayout c gateSource tagBase).count) (j : Fin 3) :
    let slot := packedIncidenceSlot program width (TagTape.circuitLayout c gateSource tagBase).count
      hn hh (v, j)
    ((checkerWords program width (checkerRecords c gateSource tagBase))[slot.1.val]?).bind
      (fun word => word[slot.2.val]?) = some (.inr (3 * v.val + j.val)) := by
  let V := (TagTape.circuitLayout c gateSource tagBase).count
  let slot := packedIncidenceSlot program width V hn hh (v, j)
  let records := checkerRecords c gateSource tagBase
  let words := checkerWords program width records
  let idRaw := 3 * v.val + j.val
  let got : Option (Bool ⊕ ℕ) := words[slot.1.val]?.bind (fun word => word[slot.2.val]?)
  have h (label : ℕ → Bool) : got.map (Sum.elim id label) = some (label idRaw) := by
    let vs := labelledChecks records label
    have hlen : vs.length = V := by
      simp only [vs, labelledChecks, List.length_map, records, checkerRecords, List.length_ofFn, V]
    let vv : Fin vs.length := ⟨v.val, hlen ▸ v.isLt⟩
    have he := packedIncidenceSlot_eval program width hn hh vs vv j
    have hr : vs[vv.val] (Fin.natAdd 8 j) = label idRaw := by
      let record := VertexCheck.ofTable
        (vertexTable (TagTape.circuitKind c gateSource tagBase v).test)
        (fun k => label (3 * v.val + k.val))
      have hget : vs[vv.val]? = some record := by
        simp only [vs, labelledChecks, List.getElem?_map, records, checkerRecords,
          List.getElem?_ofFn, vv, v.isLt, dite_true, Option.map_some]
        rfl
      rw [List.getElem?_eq_getElem vv.isLt, Option.some.injEq] at hget
      rw [hget]
      exact Fin.append_right _ _ _
    have he' :
        (((vertexBatches width vs).map (vertexWord program width))[slot.1.val]?).bind
          (fun word => word[slot.2.val]?) = some (label idRaw) := he.trans (congrArg some hr)
    rw [← slot_map, show words.map (List.map (Sum.elim id label)) = _ from
      checkerWords_eval program width records label]
    exact he'
  change got = _
  cases hgot : got with
  | none => simpa only [hgot, Option.map_none, reduceCtorEq] using h (fun _ => false)
  | some s =>
    cases s with
    | inl b =>
      have hb := h (fun _ => !b)
      rw [hgot] at hb
      cases b <;> contradiction
    | inr raw =>
      have he := h (fun p => decide (p = idRaw))
      simp only [hgot, Option.map_some, Sum.elim_inr, decide_true, Option.some.injEq,
        decide_eq_true_eq] at he
      rw [he]

/-- Each coordinate on the emitted packed pair tape reads precisely its raw endpoint
from the canonical checker word. -/
theorem checkerWords_matchedPorts (program : Desc) (width base gateSource tagBase : ℕ)
    (m : ℕ → ℕ) (tab : ConsumerTable (consumerLayout c base) m)
    (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ width)
    (i : Fin (consumerLayout c base).count) (j : Fin 4) :
    let L := consumerLayout c base
    let coords := matchedPackedPorts L m tab program width hn hh (i, j)
    ((checkerWords program width (checkerRecords c gateSource tagBase))[coords.1.val]?).bind
      (fun word => word[coords.2.val]?) =
        some (.inr (matchedPorts L m tab (i, j)).val) := by
  let L := consumerLayout c base
  let raw := matchedPorts L m tab (i, j)
  let endpoint := rawCoordinates (L.wireCount + L.count) raw
  have h := checkerWords_incidence c program width gateSource tagBase hn hh endpoint.1 endpoint.2
  have hr : 3 * endpoint.1.val + endpoint.2.val = raw.val := rawCoordinates_val _ _
  rw [hr] at h
  exact h

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

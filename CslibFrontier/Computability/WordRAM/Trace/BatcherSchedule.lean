/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor
import CslibFrontier.Computability.WordRAM.Trace.BitonicCircuit
import all CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor
import all CslibFrontier.Computability.Circuit.Boolean.Sorting
import all CslibFrontier.Computability.Circuit.Encoding.Combinators

/-!
# The serialized recursive schedule of the Batcher sorter
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherSchedule

open Circuits Circuits.Boolean
open BitonicSort (mergeTraceSize sortTraceSize)

/-- One contiguous comparison layer appears at a record base with a fixed comparison direction. -/
structure Layer where
  /-- First record index of the layer. -/
  base : ℕ
  /-- Number of pairs, or equivalently the distance between compared records. -/
  pairs : ℕ
  /-- Direction of all comparisons in this layer. -/
  up : Bool

/-- The top layer is serialized before the two recursive merges. -/
def mergeSchedule : ℕ → ℕ → Bool → List Layer
  | 0, _, _ => []
  | d + 1, base, up =>
      ⟨base, BitonicSort.arity d, up⟩ ::
        (mergeSchedule d base up ++ mergeSchedule d (base + BitonicSort.arity d) up)

/-- The two disjoint sorts are serialized before the merging layers. -/
def sortSchedule : ℕ → ℕ → Bool → List Layer
  | 0, _, _ => []
  | d + 1, base, up =>
      sortSchedule d base true ++ sortSchedule d (base + BitonicSort.arity d) false ++
        mergeSchedule (d + 1) base up

/-- Sum the number of local compare-exchange templates used by a list of layers. -/
def count (schedule : List Layer) : ℕ := (schedule.map Layer.pairs).sum

@[simp] private theorem count_append (xs ys : List Layer) :
    count (xs ++ ys) = count xs + count ys := by simp [count]

/-- The merge schedule enumerates exactly its recorded compare-exchanges. -/
theorem count_merge (d base : ℕ) (up : Bool) :
    count (mergeSchedule d base up) = mergeTraceSize d := by
  induction d generalizing base with
  | zero => rfl
  | succ d ih =>
    simp only [mergeSchedule, mergeTraceSize, show ∀ (p : Layer) (ps : List Layer),
      count (p :: ps) = p.pairs + count ps from fun _ _ => rfl, count_append, ih]

/-- The sort schedule enumerates exactly its recorded compare-exchanges. -/
theorem count_sort (d base : ℕ) (up : Bool) :
    count (sortSchedule d base up) = sortTraceSize d := by
  induction d generalizing base up with
  | zero => rfl
  | succ d ih =>
    simp only [sortSchedule, count_append, count_merge, ih, sortTraceSize]

private def within (base records : ℕ) (p : Layer) : Prop :=
  base ≤ p.base ∧ p.base + (p.pairs + p.pairs) ≤ base + records ∧ 0 < p.pairs

private theorem arity_pos (d : ℕ) : 0 < BitonicSort.arity d := by
  induction d with
  | zero => decide
  | succ d hd => simp only [BitonicSort.arity]; omega

private theorem within_lo {b n : ℕ} {p : Layer} (h : within b n p) : within b (n + n) p :=
  ⟨h.1, by have := h.2.1; omega, h.2.2⟩

private theorem within_hi {b n : ℕ} {p : Layer} (h : within (b + n) n p) :
    within b (n + n) p :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2⟩

/-- Every emitted merge layer stays inside the stated contiguous record interval. -/
theorem merge_mem (d base : ℕ) (up : Bool) {p : Layer} (h : p ∈ mergeSchedule d base up) :
    base ≤ p.base ∧
      p.base + (p.pairs + p.pairs) ≤ base + BitonicSort.arity d ∧ 0 < p.pairs := by
  induction d generalizing base with
  | zero => simp [mergeSchedule] at h
  | succ d ih =>
    simp only [mergeSchedule, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨le_rfl, le_rfl, arity_pos d⟩
    · exact within_lo (ih base h)
    · exact within_hi (ih (base + BitonicSort.arity d) h)

/-- Every emitted sorting layer stays inside the stated contiguous record interval. -/
theorem sort_mem (d base : ℕ) (up : Bool) {p : Layer} (h : p ∈ sortSchedule d base up) :
    base ≤ p.base ∧
      p.base + (p.pairs + p.pairs) ≤ base + BitonicSort.arity d ∧ 0 < p.pairs := by
  induction d generalizing base up with
  | zero => simp [sortSchedule] at h
  | succ d ih =>
    simp only [sortSchedule, List.mem_append] at h
    rcases h with (h | h) | h
    · exact within_lo (ih base true h)
    · exact within_hi (ih (base + BitonicSort.arity d) false h)
    · exact merge_mem (d + 1) base up h

private def ops {n o : ℕ} (c : Circuit signature n o) : List Circuits.Boolean.Op :=
  c.code.1.map Prod.fst

@[simp] private theorem ops_comp {n m o : ℕ} (a : Circuit signature n m)
    (b : Circuit signature m o) : ops (b.comp a) = ops a ++ ops b := by
  simp [ops, Circuit.code_comp, Circuit.compCode, Function.comp_def]

@[simp] private theorem ops_wiring {n m : ℕ} (f : Fin m → Fin n) :
    ops (Circuit.wiring signature f) = [] := by simp [ops, Circuit.code_wiring]

@[simp] private theorem ops_append {n a b : ℕ} (l : Circuit signature n a)
    (r : Circuit signature n b) : ops (l.append r) = ops l ++ ops r := by
  simp [ops, Circuit.code_append, Circuit.appendCode, Function.comp_def]

@[simp] private theorem ops_parallel {n m a b : ℕ} (l : Circuit signature n a)
    (r : Circuit signature m b) : ops (l.parallel r) = ops l ++ ops r := by
  simp [Circuit.parallel]

@[simp] private theorem ops_replicate {n m : ℕ} (c : Circuit signature n m) (k : ℕ) :
    ops (c.replicate k) = (List.replicate k (ops c)).flatten := by
  simp [ops, Circuit.code_replicate, Circuit.replicateCode,
    List.flatMap_def, Function.comp_def, List.map_const']

private theorem ops_layer {k r : ℕ} (key : Fin k → Fin r) (n : ℕ) (up : Bool) :
    ops (bitonicSortTraceCircuit.layer key n up) =
      (List.replicate n (ops (comparator key up))).flatten := by
  simp [bitonicSortTraceCircuit.layer, comparator]

private theorem ops_halves {n r a b : ℕ} (l : Circuit signature (n * r) (a * 2 + n * r))
    (u : Circuit signature (n * r) (b * 2 + n * r)) :
    ops (bitonicSortTraceCircuit.halves l u) = ops l ++ ops u := by
  simp [bitonicSortTraceCircuit.halves, bitonicSortTraceCircuit.collect]

private theorem ops_chain {i a b n m r : ℕ}
    (l : Circuit signature i (a * 2 + n * r))
    (u : Circuit signature (n * r) (b * 2 + m * r)) :
    ops (bitonicSortTraceCircuit.chain l u) = ops l ++ ops u := by
  simp [bitonicSortTraceCircuit.chain, Circuit.id]

/-- Concatenate the literal opcode tape of each comparator in recursive layer order. -/
def scheduleOpcodes {k r : ℕ} (key : Fin k → Fin r) (schedule : List Layer) : List ℕ :=
  schedule.flatMap fun stage =>
    (List.replicate stage.pairs (ops (comparator key stage.up) |>.map
      Circuits.Boolean.Op.toNat)).flatten

private theorem scheduleOpcode_merge {k r : ℕ} (key : Fin k → Fin r) (d base : ℕ)
    (up : Bool) :
    (ops (bitonicMergeTraceCircuit key d up)).map Circuits.Boolean.Op.toNat =
      scheduleOpcodes key (mergeSchedule d base up) := by
  induction d generalizing base with
  | zero => simp [scheduleOpcodes, mergeSchedule, bitonicMergeTraceCircuit]
  | succ d ih =>
    rw [bitonicMergeTraceCircuit]
    erw [ops_chain, ops_layer, ops_halves]
    simp only [List.map_append, List.map_flatten, List.map_replicate]
    rw [congrArg₂ (fun a b : List ℕ => a ++ b) (ih base) (ih (base + BitonicSort.arity d))]
    simp [scheduleOpcodes, mergeSchedule]

private theorem scheduleOpcode_sort {k r : ℕ} (key : Fin k → Fin r) (d base : ℕ) (up : Bool) :
    (ops (bitonicSortTraceCircuit key d up)).map Circuits.Boolean.Op.toNat =
      scheduleOpcodes key (sortSchedule d base up) := by
  induction d generalizing base up with
  | zero => simp [scheduleOpcodes, sortSchedule, bitonicSortTraceCircuit]
  | succ d ih =>
    rw [bitonicSortTraceCircuit]
    erw [ops_chain, ops_halves]
    rw [List.map_append, List.map_append, ih base true, ih (base + BitonicSort.arity d) false]
    erw [scheduleOpcode_merge key (d + 1) base up]
    simp [scheduleOpcodes, sortSchedule]

/-- The schedule emits the exact normalized opcode tape of the actual traced sorter. -/
theorem traced_opcodes {k r : ℕ} (key : Fin k → Fin r) (d base : ℕ) (up : Bool) :
    (graphDescription (bitonicSortTraceCircuit key d up).code).2 =
      scheduleOpcodes key (sortSchedule d base up) := by
  simpa [graphDescription, ops, List.map_map, Function.comp_def] using
    scheduleOpcode_sort key d base up

/-- The record-only sorter in the sort checker uses exactly the same scheduled opcodes. -/
theorem sorter_opcodes {k r : ℕ} (key : Fin k → Fin r) (d base : ℕ)
    (up : Bool) (hr : r ≠ 0) :
    (graphDescription (bitonicSortCircuit key d up).code).2 =
      scheduleOpcodes key (sortSchedule d base up) := by
  simpa [bitonicSortCircuit, hr, graphDescription, Circuit.code_comp,
    Circuit.compCode, Circuit.code_wiring] using traced_opcodes key d base up

/-- A comparator's place in the serialized schedule consists of its layer and its pair index. -/
abbrev Comparison := Layer × ℕ

/-- Expand layers in pair order, preserving their physical location and direction. -/
def comparisons (schedule : List Layer) : List Comparison :=
  schedule.flatMap fun stage => (List.range stage.pairs).map (stage, ·)

private theorem comparisons_append (a b : List Layer) :
    comparisons (a ++ b) = comparisons a ++ comparisons b := List.flatMap_append ..

private theorem comparisons_length (schedule : List Layer) :
    (comparisons schedule).length = count schedule := by
  induction schedule with
  | nil => rfl
  | cons a as ih => simp [comparisons, count]

/-- Find one merge comparison by descending only the branch containing its ordinal. -/
def mergeAt : ℕ → ℕ → Bool → ℕ → Option Comparison
  | 0, _, _, _ => none
  | d + 1, base, up, i =>
    let half := BitonicSort.arity d
    if i < half then some (⟨base, half, up⟩, i)
    else if i - half < mergeTraceSize d then mergeAt d base up (i - half)
    else mergeAt d (base + half) up (i - half - mergeTraceSize d)

/-- Recover one sorting comparison in recursive gate order, without enumerating earlier layers. -/
def sortAt : ℕ → ℕ → Bool → ℕ → Option Comparison
  | 0, _, _, _ => none
  | d + 1, base, up, i =>
    if i < sortTraceSize d then sortAt d base true i
    else if i - sortTraceSize d < sortTraceSize d then
      sortAt d (base + BitonicSort.arity d) false (i - sortTraceSize d)
    else mergeAt (d + 1) base up (i - sortTraceSize d - sortTraceSize d)

/-- Direct merge lookup returns exactly the comparison at the requested ordinal. -/
theorem mergeAt_eq (d base : ℕ) (up : Bool) (i : ℕ) :
    mergeAt d base up i = (comparisons (mergeSchedule d base up))[i]? := by
  induction d generalizing base i with
  | zero => rfl
  | succ d ih =>
    rw [mergeAt, mergeSchedule]
    change _ = (((List.range (BitonicSort.arity d)).map
      (fun j => ((⟨base, BitonicSort.arity d, up⟩ : Layer), j))) ++
      comparisons (mergeSchedule d base up ++ mergeSchedule d (base + BitonicSort.arity d) up))[i]?
    by_cases h : i < BitonicSort.arity d
    · rw [ite_eq_left h, List.getElem?_append_left (by simpa using h)]
      have hp : i < 2 ^ d := by simpa only [BitonicSort.arity_eq_two_pow] using h
      simp [hp]
    · rw [ite_eq_right h, List.getElem?_append_right (by simpa using Nat.le_of_not_gt h),
        List.length_map, List.length_range, comparisons_append]
      by_cases h' : i - BitonicSort.arity d < mergeTraceSize d
      · rw [ite_eq_left h', List.getElem?_append_left (by
          rwa [comparisons_length, count_merge]), ih]
      · rw [ite_eq_right h', List.getElem?_append_right (by
          rw [comparisons_length, count_merge]
          omega), comparisons_length, count_merge, ih]

/-- Direct sort lookup returns exactly the comparison in recursive serialization order. -/
theorem sortAt_eq (d base : ℕ) (up : Bool) (i : ℕ) :
    sortAt d base up i = (comparisons (sortSchedule d base up))[i]? := by
  induction d generalizing base up i with
  | zero => rfl
  | succ d ih =>
    rw [sortAt, sortSchedule, comparisons_append, comparisons_append, List.append_assoc]
    by_cases h : i < sortTraceSize d
    · rw [ite_eq_left h, List.getElem?_append_left (by rwa [comparisons_length, count_sort]), ih]
    · rw [ite_eq_right h, List.getElem?_append_right (by
        rw [comparisons_length, count_sort]
        omega), comparisons_length, count_sort]
      by_cases h' : i - sortTraceSize d < sortTraceSize d
      · rw [ite_eq_left h', List.getElem?_append_left (by
          rwa [comparisons_length, count_sort]), ih]
      · rw [ite_eq_right h', List.getElem?_append_right (by
          rw [comparisons_length, count_sort]
          omega), comparisons_length, count_sort, mergeAt_eq]

/-- Both records named by a lookup lie in the original record array. -/
theorem sortAt_bounds (d base : ℕ) (up : Bool) (i : ℕ) (c : Comparison)
    (h : sortAt d base up i = some c) :
    base ≤ c.1.base + c.2 ∧ c.1.base + c.2 < c.1.base + c.1.pairs + c.2 ∧
      c.1.base + c.1.pairs + c.2 < base + BitonicSort.arity d := by
  rw [sortAt_eq] at h
  have hm : c ∈ comparisons (sortSchedule d base up) := List.mem_of_getElem? h
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hm
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hr
  have hn := List.mem_range.mp hj
  subst c
  have hb := sort_mem d base up hp
  dsimp only at hb ⊢
  omega

/-- The sort checker serializes the scheduled comparisons before the final equality circuit. -/
theorem sortCheck_opcodes {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) (hr : r ≠ 0) :
    let t := BitonicSort.arity d * r
    let equal := (Formula.equalBits (Fin.castAdd t) (Fin.natAdd t)).toCircuit
    (graphDescription (sortCheck key d).code).2 =
      scheduleOpcodes key (sortSchedule d 0 true) ++ (graphDescription equal.code).2 := by
  intro t equal
  have h (a b : ℕ) (c : Circuit signature a b) :
      (graphDescription c.code).2 = (ops c).map Circuits.Boolean.Op.toNat := by
    simp [graphDescription, ops, List.map_map, Function.comp_def]
  rw [h _ _ (sortCheck key d), sortCheck, ops_comp, ops_parallel]
  have hi : ops (Circuit.id signature t) = [] := by simp [Circuit.id]
  rw [hi, List.append_nil, List.map_append, ← h _ _ (bitonicSortCircuit key d true),
    sorter_opcodes key d 0 true hr, ← h _ _ equal]

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherSchedule

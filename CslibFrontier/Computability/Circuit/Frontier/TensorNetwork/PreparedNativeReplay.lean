/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceClaim

/-!
# The native replay of the actual prepared contraction maps

A replay enumerates exactly the addressed map occurrences of this fixed
terminal history. Its rows must carry the literal selected global labels
of those occurrences, including their original multiplicities. The native
comparison checks the dense claim of the same terminal contraction.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Cslib.WordRAM Finset SixPartyLayout
open NativeOccurrenceReplay

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A : W → Type} (eval : PreparedContraction N M place A) (v : W) {k r : ℕ}
  {scalar : Fin k → K} (bank : eval.ScalarBank v scalar)
  (h : eval.Hidden v) (bits : (e : F) → BitString (M.width e))

/-- Exactly one physical row for each actual prepared map occurrence. -/
structure NativeReplay (r : ℕ) where
  /-- The actual native frames and scalar labels in visitation order. -/
  rows : List (Row r k)
  /-- The row-to-occurrence order, without deleting or duplicating any occurrence. -/
  order : Fin rows.length ≃ eval.Map v
  /-- The labels are precisely the selected global parameters of that actual occurrence. -/
  labels : ∀ i : Fin rows.length, rows[i.val].selected.map List.ofFn =
    (eval.selectParameters v h bits (order i)).map
      (fun names => List.ofFn (bank.number (order i) ∘ names))

/-- Turn a physical frame at every original map address into a replay of exactly those maps. -/
noncomputable def NativeReplay.ofRows (frames : eval.Map v → Row r k)
    (labels : ∀ m, (frames m).selected.map List.ofFn =
      (eval.selectParameters v h bits m).map
        (fun names => List.ofFn (bank.number m ∘ names))) : eval.NativeReplay v bank h bits r := by
  letI := eval.mapFinite v
  letI := Fintype.ofFinite (eval.Map v)
  let order := (Fintype.equivFin (eval.Map v)).symm
  let rows := List.ofFn (frames ∘ order)
  have length : rows.length = Fintype.card (eval.Map v) := List.length_ofFn
  let castOrder := (finCongr length).trans order
  refine ⟨rows, castOrder, ?_⟩
  intro i
  have atIndex : rows[i.val] = frames (castOrder i) := by
    change (List.ofFn (frames ∘ order))[i.val] = _
    rw [List.getElem_ofFn]
    rfl
  rw [atIndex]
  exact labels (castOrder i)

variable (replay : eval.NativeReplay v bank h bits r)

private theorem listed_count (row : Row r k) (j : Fin k) :
    (row.selected.map List.ofFn).elim 0 (fun labels => labels.count j) = row.count j := by
  unfold Row.count exponent
  cases row.selected <;> simp [List.count_ofFn]

private theorem listed_occurrenceCount (m : eval.Map v) (j : Fin k) :
    ((eval.selectParameters v h bits m).map
      (fun names => List.ofFn (bank.number m ∘ names))).elim 0 (fun labels => labels.count j) =
      eval.occurrenceCount v bank h bits m j := by
  unfold occurrenceCount exponent
  cases eval.selectParameters v h bits m <;> simp [List.count_ofFn]

/-- The runtime counters contain exactly the dense claim of the selected contraction. -/
theorem NativeReplay.count_eq_claim (j : Fin k) :
    NativeOccurrenceReplay.count replay.rows j = eval.claim v bank h bits j := by
  classical
  let : Finite (eval.Map v) := eval.mapFinite v
  let : Fintype (eval.Map v) := Fintype.ofFinite _
  have countRow (i : Fin replay.rows.length) :
      replay.rows[i.val].count j = eval.occurrenceCount v bank h bits (replay.order i) j := by
    rw [← listed_count, replay.labels, listed_occurrenceCount]
  have enumeration : (List.ofFn fun i : Fin replay.rows.length => replay.rows[i.val].count j) =
      replay.rows.map (fun row => row.count j) := by
    change List.ofFn ((fun row => row.count j) ∘ (fun i => replay.rows[i.val])) = _
    rw [← List.map_ofFn, List.ofFn_getElem]
  change (replay.rows.map fun row => row.count j).sum =
    ∑ m : eval.Map v, eval.occurrenceCount v bank h bits m j
  rw [← enumeration, List.sum_ofFn]
  exact Fintype.sum_equiv replay.order _ _ countRow

/-- The native row admissions hold exactly when all addressed local maps admit. -/
theorem NativeReplay.admit_iff :
    (∀ row ∈ replay.rows, row.selected.isSome) ↔
      ∀ m, (eval.selectParameters v h bits m).isSome := by
  have same (i : Fin replay.rows.length) : replay.rows[i.val].selected.isSome =
      (eval.selectParameters v h bits (replay.order i)).isSome := by
    have mapSome {U V : Type} (f : U → V) (o : Option U) :
        (o.map f).isSome = o.isSome := by cases o <;> rfl
    have eq := congrArg Option.isSome (replay.labels i)
    simpa only [mapSome] using eq
  constructor
  · intro all m
    obtain ⟨i, rfl⟩ := replay.order.surjective m
    rw [← same i]
    exact all _ (List.getElem_mem i.isLt)
  · intro all row found
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp found
    rw [same ⟨i, hi⟩]
    exact all _

/-- The actual native replay checks the map claim of the entire selected history. -/
theorem NativeReplay.exec (code : Actor r) (L : NativeOccurrenceReplay.Layout)
    (claim : ℕ) (mem : ℕ → ℕ) {w : ℕ}
    (hOrder : L.inputsEnd ≤ L.counters) (hClaim : claim + k ≤ L.inputsEnd)
    (hEnd : Fits w (L.counters + k)) (hOne : Fits w 1) (hReg : 0 < r)
    (hFrames : L.frames + r * replay.rows.length ≤ L.inputsEnd)
    (hReady : ∀ row ∈ replay.rows, ∀ m, (∀ a < L.inputsEnd, m a = mem a) →
      (∀ j : Fin k, Fits w (m (L.counters + j.val) + row.copies)) → Runs code L w row m)
    (hWords : ∀ (i : Fin replay.rows.length) (j : Fin r),
      mem (L.frames + r * i.val + j.val) = replay.rows[i.val].words j)
    (hCap : Fits w (replay.rows.map Row.copies).sum) :
    ∃ y, ExecWithin w (Checked.code code) (Checked.initial L claim replay.rows.length k mem) y
        (Checked.ticks replay.rows k) ∧
      y.regs Checked.verdict ≤ 1 ∧
      (y.regs Checked.verdict = 1 ↔ (∀ m, (eval.selectParameters v h bits m).isSome) ∧
        ∀ j : Fin k, mem (claim + j.val) = eval.claim v bank h bits j) ∧
      (∀ j : Fin k, y.mem (L.counters + j.val) = eval.claim v bank h bits j) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, small, admit, counters, frame⟩ := Checked.exec code L claim replay.rows mem
    hOrder hClaim hEnd hOne hFrames hReg hReady hWords hCap
  refine ⟨y, run, small, ?_, ?_, frame⟩
  · simpa only [replay.admit_iff, replay.count_eq_claim] using admit
  · simpa only [replay.count_eq_claim] using counters

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

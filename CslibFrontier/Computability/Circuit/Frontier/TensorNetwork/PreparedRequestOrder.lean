/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCompactPreparedGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSourceGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage

/-!
# Exact coverage of the prepared sources by the typed request order

A permutation of the actual ordinal order allows dependent reads to happen
after their writers. It still writes every interval exactly once.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open WordRAM SixPartyLayout.NativeMotifInput TerminalRecordGather BinaryLane.PlacementTable
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
  {M : WidthNetwork src' dst' K} {place : V → W} {Address : W → Type}
  (eval : PreparedContraction N M place Address) (v : W) (h : eval.Hidden v)
  (bits : (a : F) → BitString (M.width a)) {count : ℕ} (order : Address v ≃ Fin count)

local notation "layout" => eval.sourceLayout v h bits order
local notation "output" => eval.outputBase v h bits order
local notation "source" => eval.sourceAddress v h bits order

/-- A distinct, later canonical record starts after the whole earlier interval. -/
theorem sourceAddress_end_le_of_lt {i j : Fin count} (before : i < j) :
    (source) i + (layout).lengths i ≤ (source) j := by
  have offsets := Packing.offset_add_le_offset (layout).lengths id before
  exact (Nat.add_assoc ..).le.trans (Nat.add_le_add_left offsets (3 * count))

/-- Each typed record contributes one request, with visit order chosen independently of packing. -/
def requestsIn (schedule : Equiv.Perm (Fin count)) (request : Address v → Request) : List Request :=
  List.ofFn (fun i => request (order.symm (schedule i)))

variable (schedule : Equiv.Perm (Fin count)) (request : Address v → Request)
  (writes : ∀ key, eval.WritesRecord v h bits order (request key) key)

/-- Every typed source record occurs in the visit order, including empty rows. -/
theorem requestsIn_mem (key : Address v) :
    request key ∈ requestsIn v order schedule request := by
  apply List.mem_ofFn.mpr
  refine ⟨schedule.symm (order key), ?_⟩
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

include writes

/-- The native request list covers every typed source interval. -/
theorem requestsIn_cover :
    eval.CoversSource v h bits order (requestsIn v order schedule request) := by
  intro key _
  exact ⟨request key, requestsIn_mem v order schedule request key, writes key⟩

/-- Either physical order of distinct visit positions gives disjoint destination fields. -/
theorem requestsIn_pairwise :
    (requestsIn v order schedule request).Pairwise
      (fun q t => q.dst + q.padded ≤ t.dst ∨ t.dst + t.padded ≤ q.dst) := by
  rw [requestsIn, List.pairwise_ofFn]
  intro i j earlier
  let a := order.symm (schedule i)
  let b := order.symm (schedule j)
  have ai : order a = schedule i := order.apply_symm_apply _
  have bj : order b = schedule j := order.apply_symm_apply _
  have na : order a ≠ order b := by
    rw [ai, bj]
    exact fun same => (ne_of_lt earlier) (schedule.injective same)
  change (request a).dst + (request a).padded ≤ (request b).dst ∨
    (request b).dst + (request b).padded ≤ (request a).dst
  rw [(writes a).address, (writes b).address, (writes a).width, (writes b).width]
  rcases lt_or_gt_of_ne na with forward | backward
  · exact Or.inl (eval.sourceAddress_end_le_of_lt v h bits order forward)
  · exact Or.inr (eval.sourceAddress_end_le_of_lt v h bits order backward)

/-- All actual requests end by the prepared source area. -/
theorem requestsIn_end (q : Request) (member : q ∈ requestsIn v order schedule request) :
    q.dst + q.padded ≤ output := by
  obtain ⟨i, fromKey⟩ := List.mem_ofFn.mp member
  subst q
  let key := order.symm (schedule i)
  have one := writes key
  change (request key).dst + (request key).padded ≤ _
  rw [one.address, one.width]
  exact (eval.sourceMemory_rows v h bits order).sourceBefore (order key)

/-- With a bound on each field, the three native passes use linear work in the record count. -/
theorem requestsIn_clock_le (W : ℕ) (bounded : ∀ key, (layout).width key ≤ W) :
    let xs := requestsIn v order schedule request
    36 * xs.length + 2 + (ticks xs + (7 * (layout).extent + 36 * count + 7)) ≤
      (14 * W + 104) * count + 11 := by
  intro xs
  have length : xs.length = count := List.length_ofFn
  have field (q : Request) (member : q ∈ xs) : q.padded ≤ W := by
    obtain ⟨i, same⟩ := List.mem_ofFn.mp member
    rw [← same, (writes (order.symm (schedule i))).width]
    exact bounded ((layout).order.symm (order (order.symm (schedule i))))
  have time := ticks_le xs W field
  have size := (layout).extent_le W bounded
  rw [length] at time ⊢
  calc
    _ ≤ 36 * count + 2 + ((7 * W + 32) * count + 2 + (7 * (count * W) + 36 * count + 7)) := by
      gcongr
    _ = _ := by ring

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CountingSort
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
public import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Data.List.NodupEquivFin

/-!
# Contiguous lists of old positions at a shrinking destination

Stable counting sort groups two-word records by their selected destination. The
common fiber size gives the starting offset of every list. Reading successive
source words there enumerates exactly the old positions that enter that tensor.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open Algorithms.WordRAM WordRAM WordRAM.Realization DataStructure

variable {n m : ℕ} (owner : Fin n → Fin m)

/-- A placement record holds the destination followed by the original vertex number. -/
def row (i : Fin n) : Fin 2 → ℕ := ![(owner i).val, i.val]

/-- Initial placement records are emitted in old-vertex order. -/
def rows := (List.finRange n).map (row owner)

/-- Reading both fields of each placement record in source order. -/
theorem holdsRecords_rows_iff {base : ℕ} {mem : ℕ → ℕ} :
    HoldsRecords 2 base (rows owner) mem ↔ ∀ i : Fin n,
      mem (base + 2 * i.val) = (owner i).val ∧ mem (base + 2 * i.val + 1) = i.val := by
  rw [Fin.forall_iff]
  unfold HoldsRecords rows
  simp [row, Fin.forall_fin_two]

/-- The sources of one destination, preserving their original order. -/
def sources (v : ℕ) := (List.finRange n).filter fun i => decide ((owner i).val = v)

/-- Reading the destination list gives a bijection onto its physical source fiber. -/
def sourceEquiv (v : Fin m) : Fin (sources owner v).length ≃ {u // owner u = v} :=
  (List.Nodup.getEquiv _ (List.nodup_finRange n |>.filter _)).trans
    (Equiv.subtypeEquivRight fun u => by simp [Fin.ext_iff])

/-- Each list has the same length as its physical fiber. -/
theorem sources_length {q : ℕ} (regular : ∀ v, Nat.card {u // owner u = v} = q)
    (v : Fin m) : (sources owner v).length = q := by
  rw [← regular v, ← Nat.card_congr (sourceEquiv owner v), Nat.card_fin]

/-- Fixed-stride index of a source within a regular fiber. -/
def sourceAt {q : ℕ} (regular : ∀ v, Nat.card {u // owner u = v} = q) (v : Fin m) :
    Fin q ≃ {u // owner u = v} :=
  (finCongr (sources_length owner regular v).symm).trans (sourceEquiv owner v)

/-- Exact row read at an offset within a sorted destination list. -/
theorem sorted_get {q : ℕ} (regular : ∀ v, Nat.card {u // owner u = v} = q)
    (v : Fin m) (j : Fin q) :
    (countingSortPure m (fun a => a 0) (rows owner))[v.val * q + j.val]? =
      some (row owner (sourceAt owner regular v j).val) := by
  let group (k : ℕ) := (rows owner).filter fun a => decide (a 0 = k)
  have hgroup (k : ℕ) : group k = (sources owner k).map (row owner) := by
    unfold group rows sources
    rw [List.filter_map]
    rfl
  have hlen : ∀ k ∈ List.range m, (group k).length = q := by
    intro k hk
    rw [hgroup, List.length_map]
    exact sources_length owner regular ⟨k, List.mem_range.mp hk⟩
  have h := List.getElem?_flatMap_mul_add (List.range m) group q hlen (i := v.val) (j := j.val)
    (by simpa only [List.length_range] using v.isLt) j.isLt
  rw [List.getElem_range, hgroup] at h
  apply h.trans
  rw [List.getElem?_map, List.getElem?_eq_getElem
    (by rw [sources_length owner regular]; exact j.isLt)]
  rfl

/-- Framed linear-cost memory program that constructs every list with one
stable counting sort. Each queried source word belongs exactly to the given fiber. -/
theorem sort_spec {w base q : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (regular : ∀ v, Nat.card {u // owner u = v} = q)
    (input : HoldsRecords 2 base (rows owner) s.mem) (allocated : base + 2 * n ≤ s.frontier)
    (fits : Fits w (s.frontier + m + 2 * n)) :
    Memory.FramedTriple w s (countingSortProg ⟨m, n, 2, 0, base⟩) (10 * n + 3 * m + 2) ∅
      fun out s' => out.base = s.frontier + m ∧ out.Allocated s' ∧
        s'.frontier = s.frontier + m + 2 * n ∧ Memory.WellFormed w s' ∧
        ∀ (v : Fin m) (j : Fin q), s'.mem (out.base + 2 * (v.val * q + j.val) + 1) =
          (sourceAt owner regular v j).val.val := by
  have len : (rows owner).length = n := by simp [rows]
  have keys : ∀ a ∈ rows owner, a (0 : Fin 2) < m := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (owner i).isLt
  have h := countingSortProg_spec (keyOff := 0) hwf input (len.symm ▸ allocated)
    (by decide) keys (len.symm ▸ fits)
  rw [len] at h
  refine h.mono (by omega) fun out s' ⟨hout, ha, hf, hw, stored⟩ => ?_
  refine ⟨congrArg Block.base hout, ha, hf, hw, fun v j => ?_⟩
  have lookup := sorted_get owner regular v j
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp lookup
  exact (stored _ hi 1).trans (congrFun eq 1)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Algorithms.WordRAM WordRAM WordRAM.Realization DataStructure

/-- The storage index for a vertex is its base followed by the binary lane. -/
def positionNumber (n r : ℕ) : Fin n × BitString r ≃ Fin (n * 2 ^ r) :=
  ((Equiv.refl (Fin n)).prodCongr (BitString.equivFin r)).trans finProdFinEquiv

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Destination key written in the old-vertex table for a selected physical layout. -/
def ownerKey (u : Fin (n * 2 ^ shrinkBits j r)) : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r) :=
  positionNumber _ _ (step.place ((positionNumber _ _).symm u))

/-- A key fiber decodes precisely to the numbered old positions assigned to the destination. -/
def ownerFiber (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r)) :
    {u // step.ownerKey u = v} ≃ {u // step.place u = (positionNumber _ _).symm v} :=
  Equiv.subtypeEquiv (positionNumber _ _).symm fun _ => (positionNumber _ _).eq_symm_apply.symm

theorem card_ownerKey (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r)) :
    Nat.card {u // step.ownerKey u = v} = 2 ^ (2 * 2 ^ j + 1) * 2 ^ j :=
  (Nat.card_congr (step.ownerFiber v)).trans (step.card_fiber _)

/-- The sorted source word at every offset of a physical destination's row, viewed
as an exact enumeration of its old numbered tensors. -/
def sourceNumber (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r)) :
    Fin (2 ^ (2 * 2 ^ j + 1) * 2 ^ j) ≃ {u // step.place u = (positionNumber _ _).symm v} :=
  (PlacementTable.sourceAt step.ownerKey step.card_ownerKey v).trans (step.ownerFiber v)

/-- Stable placement scan on the physical old vertex records. Reading each list
recovers each assigned tensor once. Its memory cost is linear in the two level sizes. -/
theorem placementTable_spec {w base : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (input : HoldsRecords 2 base (PlacementTable.rows step.ownerKey) s.mem)
    (allocated : base + 2 * (n * 2 ^ shrinkBits j r) ≤ s.frontier)
    (fits : Fits w (s.frontier + ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r) +
      2 * (n * 2 ^ shrinkBits j r))) :
    let src := n * 2 ^ shrinkBits j r
    let dst := (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
    let q := 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
    Memory.FramedTriple w s (countingSortProg ⟨dst, src, 2, 0, base⟩) (10 * src + 3 * dst + 2) ∅
      fun table s' => table.base = s.frontier + dst ∧ table.Allocated s' ∧
        s'.frontier = s.frontier + dst + 2 * src ∧ Memory.WellFormed w s' ∧
        ∀ (v : Fin dst) (k : Fin q), s'.mem (table.base + 2 * (v.val * q + k.val) + 1) =
          (positionNumber _ _ (step.sourceNumber v k).val).val := by
  apply (PlacementTable.sort_spec step.ownerKey hwf step.card_ownerKey input allocated fits).mono
    le_rfl
  rintro table s' ⟨hb, ha, hf, hw, read⟩
  refine ⟨hb, ha, hf, hw, fun v k => ?_⟩
  rw [read]
  exact (congrArg Fin.val ((positionNumber _ _).apply_symm_apply _)).symm

end ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

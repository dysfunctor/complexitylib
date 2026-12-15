/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRank

/-!
# Flat addresses of the ordered fibers of all shrinking bundles

The native stable gather and the weighted physical order enumerate the same
fiber. Reindexing each bundle separately gives one permutation of the whole
table, including bundles whose surviving source lane is nonzero.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry PlacementTable

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Number of thick and CD positions stored at each physical bundle. -/
abbrev bundleStride (j : ℕ) := 4 * quarter (2 ^ j)

/-- The weighted sublist order indexed by a numeric bundle and physical offset. -/
def orderedAt (v : Fin (bundleCount n j r)) : Fin (bundleStride j) ≃ {u // step.arcGroup u = v} :=
  let b := (bundleNumber n j r).symm v
  let G := step.orderedBundle b
  (finCongr (by unfold bundleStride; omega)).trans (G.trans (Equiv.subtypeEquivRight
    (fun u => by rw [(bundleNumber n j r).apply_symm_apply])))

/-- Old ordinal at one flat row in the native stable gather. -/
def gatheredArc (i : Fin (bundleCount n j r * bundleStride j)) : Fin (arcCount n j r) :=
  let read (p : Fin (bundleCount n j r) × Fin (bundleStride j)) :=
    (sourceAt step.arcGroup step.card_arcGroup p.1 p.2).val
  read (finProdFinEquiv.symm i)

/-- A flat gathered row stores the original ordinal of its bundle member. -/
theorem gatheredArc_pair (v : Fin (bundleCount n j r)) (h : Fin (bundleStride j)) :
    step.gatheredArc (finProdFinEquiv (v, h)) =
      (sourceAt step.arcGroup step.card_arcGroup v h).val := by
  unfold gatheredArc
  rw [Equiv.symm_apply_apply]

/-- The destination of every gathered entry, retaining its bundle and changing only its offset. -/
def orderedDestination : Equiv.Perm (Fin (bundleCount n j r * bundleStride j)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongrRight (fun v =>
    (sourceAt step.arcGroup step.card_arcGroup v).trans (step.orderedAt v).symm)).trans
      finProdFinEquiv)

include step in
/-- The entire fixed-stride region contains one cell per original numbered dart. -/
theorem bundle_table_size : bundleCount n j r * bundleStride j = arcCount n j r := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv step.arcGroup)
  have fiber (v : Fin (bundleCount n j r)) : Fintype.card {u // step.arcGroup u = v} =
      bundleStride j := by simpa only [← Nat.card_eq_fintype_card] using step.card_arcGroup v
  simpa only [Fintype.card_sigma, fiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] using h

/-- Both comparison-key ranges fit within twice the size of the arc table. -/
theorem recordComparison_lt (v : Fin (bundleCount n j r)) (u : Fin (arcCount n j r)) :
    step.recordComparison v u < 2 * arcCount n j r := by
  obtain ⟨b, rfl⟩ := (bundleNumber n j r).surjective v
  obtain ⟨⟨a,x⟩, rfl⟩ := (arcNumber n _ _).surjective u
  simp only [recordComparison, Equiv.symm_apply_apply, relativeTicket_eq, comparisonWord]
  have less : (relativeArcNumber n j r (bundleLane b) (a, readShrinkLane j r x)).val <
      arcCount n j r := Fin.isLt _
  split <;> omega

/-- The native rank query gives the numerical offset in the reindexed physical fiber. -/
theorem rankAt_exec {w table keys : ℕ} (v : Fin (bundleCount n j r)) (x : WordRAM.Data 10)
    (e : {u // step.arcGroup u = v}) :
    let len := bundleStride j
    let item := sourceAt step.arcGroup step.card_arcGroup v
    let base := table + 2 * (v.val * len)
    x.regs 0 = base → x.regs 1 = keys → x.regs 2 = len → x.regs 3 = step.recordComparison v e.val →
    (∀ h : Fin len, x.mem (table + 2 * (v.val * len + h.val) + 1) = (item h).val.val) →
    (∀ u : Fin (arcCount n j r), x.mem (keys + u.val) = step.recordComparison (step.arcGroup u) u) →
    (∀ u < arcCount n j r, WordRAM.Fits w (x.mem (keys + u))) →
    WordRAM.Fits w (base + 2 * len) → WordRAM.Fits w (keys + arcCount n j r) → WordRAM.Fits w 2 →
    ∃ y, WordRAM.ExecWithin w NativeRank.scan x y (13 * len + 6) ∧ y.mem = x.mem ∧
      y.regs NativeRank.rank = ((step.orderedAt v).symm e).val := by
  obtain ⟨b, rfl⟩ := (bundleNumber n j r).surjective v
  intro len item base rb rk rl rt rows cached words room keyRoom two
  obtain ⟨y, run, mem, value⟩ := NativeRank.physical_exec step b x e rb rk rl rt rows cached
    words room keyRoom two
  refine ⟨y, run, mem, value.trans ?_⟩
  have agree (b' : _) (eq : b' = b) (e' : {u // step.arcGroup u = bundleNumber n j r b'})
      (he : e'.val = e.val) : ((step.orderedBundle b).symm e).val =
        ((step.orderedBundle b').symm e').val := by
    subst b'
    rw [Subtype.ext he]
  exact agree _ ((bundleNumber n j r).symm_apply_apply b) _ rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

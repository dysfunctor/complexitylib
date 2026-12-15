/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshRegionScan
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshGridCopies
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordLeafProcessor

/-!
# The physical refresh shape from the exact terminal graph

The program clears one dense maximum tape, visits the two ends of each old
numbered dart, and computes the exact grid copy counts into a second tape.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeShape

open WordRAM ShrinkVertexStep NativeIndexedPayload PlacementTable

open Cslib.Circuits.Arithmetic.ParseTable.RecordWords

/-- Four clear registers, fifteen scan registers and eight copy-count registers. -/
def code : Code .exact 27 :=
  NativeOrdered.followedBy
    (NativeOrdered.followedBy LeafProcessor.clearCode NativeRegionScan.code) NativeGridCopies.code

/-- The three bank configurations are public and depend only on tape bases and parameters. -/
def initial (T : NativeRegionScan.Arrays) (copies n p r B s : ℕ) (mem : ℕ → ℕ) : Data 27 :=
  NativeOrdered.banks
    (NativeOrdered.banks (LeafProcessor.clearInput T.maxima (n * 2 ^ r) mem)
      (NativeRegionScan.initial T n p r mem).regs)
    (NativeGridCopies.initial T.maxima copies (n * 2 ^ r) B s mem).regs

/-- A linear region cost in addition to the single pass over old numbered darts. -/
@[expose] def time (n p r : ℕ) : ℕ :=
  4 * (n * 2 ^ r) + 2 + (31 * (n * 2 ^ p * 2 ^ (p + r)) + 2) + (9 * (n * 2 ^ r) + 2)

private theorem memory_clear_outside (mem : ℕ → ℕ) (base count a : ℕ)
    (outside : a < base ∨ base + count ≤ a) : clear mem base count a = mem a := by
  apply clear_of_not_owns
  rintro ⟨lo, hi⟩
  change base ≤ a at lo
  change a < base + count at hi
  omega

variable {n p r : ℕ} {K : Type} {L : Level n (2 ^ p) (p + r)} {N : L.Network K}

/-- The dense maximum computed for each region obeys any bound on the actual old wires. -/
theorem regionMaximum_le (W : ℕ) (bounded : ∀ e, N.width e ≤ W) (v : Fin n) (g : BitString r) :
    Finset.univ.sup ((plan L N).blockWidth (v, g)) ≤ W := by
  rw [← incidentWidth_sup]
  apply Finset.sup_le
  intro e _
  unfold incidentWidth
  split
  · exact bounded e
  · exact Nat.zero_le _

/-- Compute each region's actual maximum and grid copy count from the numbered terminal graph.
The source graph, index tape and every cell outside the two outputs are preserved. -/
theorem exec {w : ℕ} (T : NativeRegionScan.Arrays) (copies B s W : ℕ) (mem : ℕ → ℕ)
    (oldWidths : ∀ e, mem (T.width + (arcNumber _ _ _ e).val) = N.width e)
    (oldRoutes : ∀ e, mem (T.route + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (L.route e)).val)
    (layout : NativeRegionScan.Layout T (n * 2 ^ p * 2 ^ (p + r)))
    (before : T.maxima + n * 2 ^ r ≤ copies) (room : Fits w (copies + n * 2 ^ r))
    (den : s * B ≠ 0) (bound : ∀ e, N.width e ≤ W) (valueRoom : Fits w (W + 1)) :
    ∃ y, ExecWithin w code (initial T copies n p r B s mem) y (time n p r) ∧
      (∀ v g, y.mem (T.maxima + regionNumber v g) =
        Finset.univ.sup ((plan L N).blockWidth (v, g))) ∧
      (∀ v g, y.mem (copies + regionNumber v g) =
        WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (v, g))) B s) ∧
      ∀ a, (a < T.maxima ∨ T.maxima + n * 2 ^ r ≤ a) →
        (a < copies ∨ copies + n * 2 ^ r ≤ a) → y.mem a = mem a := by
  let blocks := n * 2 ^ r
  have maxRoom := room.of_le (before.trans (Nat.le_add_right ..))
  obtain ⟨a, clearRun, cleared⟩ := LeafProcessor.clear_exec T.maxima blocks mem maxRoom
  have clearWithin : ExecWithin w LeafProcessor.clearCode
      (LeafProcessor.clearInput T.maxima blocks mem) a (4 * blocks + 2) :=
    ⟨_, le_rfl, clearRun⟩
  have clearFrame (b : ℕ) (out : b < T.maxima ∨ T.maxima + blocks ≤ b) : a.mem b = mem b := by
    rw [cleared, memory_clear_outside _ _ _ _ out]
  have aw (e : Arc n (2 ^ p) (p + r)) : a.mem (T.width + (arcNumber _ _ _ e).val) = N.width e :=
    (clearFrame _ (.inl ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le layout.width))).trans
      (oldWidths e)
  have ar (e : Arc n (2 ^ p) (p + r)) : a.mem (T.route + (arcNumber _ _ _ e).val) =
      (arcNumber _ _ _ (L.route e)).val :=
    (clearFrame _ (.inl ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le layout.route))).trans
      (oldRoutes e)
  have zero (k : ℕ) (hk : k < blocks) : a.mem (T.maxima + k) = 0 := by
    rw [cleared]
    exact clear_of_owns ⟨Nat.le_add_right .., Nat.add_lt_add_left hk _⟩
  obtain ⟨b, scan, maxima, scanFrame⟩ := NativeRegionScan.exec T a.mem aw ar layout maxRoom zero
  have valueFit (i : ℕ) (hi : i < blocks) :
      Fits w (WireEnergyGrid.copies (b.mem (T.maxima + i)) B s) := by
    obtain ⟨⟨v, g⟩, atI⟩ := (regionIndex n r).surjective ⟨i, hi⟩
    have i_eq : regionNumber v g = i := by
      rw [← regionIndex_val]
      exact congrArg Fin.val atI
    rw [← i_eq, maxima]
    exact valueRoom.of_le (Nat.add_le_add_right ((Nat.div_le_self ..).trans
      (regionMaximum_le W bound v g)) 1)
  obtain ⟨c, copyRun, copyCounts, copyFrame⟩ :=
    NativeGridCopies.exec T.maxima copies blocks B s b.mem before room den valueFit
  obtain ⟨ab, scanClear, same⟩ := NativeOrdered.followedBy_exec
    (regs := (NativeRegionScan.initial T n p r mem).regs) clearWithin scan
  have copyRun' : ExecWithin w NativeGridCopies.code
      (NativeGridCopies.initial T.maxima copies blocks B s ab.mem) c (9 * blocks + 2) := by
    rw [same]
    exact copyRun
  obtain ⟨y, run, lastMem⟩ := NativeOrdered.followedBy_exec
    (regs := (NativeGridCopies.initial T.maxima copies blocks B s mem).regs) scanClear copyRun'
  have regionLt (v : Fin n) (g : BitString r) : regionNumber v g < blocks :=
    regionIndex_val v g ▸ (regionIndex n r (v, g)).isLt
  refine ⟨y, run, ?_, ?_, ?_⟩
  · intro v g
    have below := (Nat.add_lt_add_left (regionLt v g) T.maxima).trans_le before
    rw [lastMem, copyFrame _ (.inl below), maxima]
  · intro v g
    rw [lastMem, copyCounts _ (regionLt v g), maxima]
  · intro a oldMax oldCopy
    rw [lastMem, copyFrame _ oldCopy, scanFrame _ oldMax, clearFrame _ oldMax]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeShape

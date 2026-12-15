/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSlotKeyRows
public import CslibFrontier.Computability.WordRAM.GroupedRanks
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Recover actual outgoing and incoming ranks from the physical endpoint gather

In either orientation, the fixed producer forms each normalized comparison key
from the six-word slot row and the original CD descriptor. Its second pass
counts all smaller keys within each degree-sized group and places the result
in absolute scratch order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeGatheredSlotRanks

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

private abbrev keyBank : Fin 30 → Fin 45 := Fin.castAdd 15
private abbrev rankBank : Fin 15 → Fin 45 := Fin.natAdd 30

/-- The exact same code serves both endpoint orientations. -/
def code : Code .exact 45 :=
  .seq (NativeChildSlotKeyRows.code.rename keyBank) (GroupedRanks.code.rename rankBank)

/-- Load the public phase dimensions into independent register banks. -/
@[expose] def initial (n j r out count slotBase descBase ordBase keyBase : ℕ) (mem : ℕ → ℕ) :
    Data 45 :=
  let keys :=
    NativeChildSlotKeyRows.initial n j r out count slotBase descBase ordBase keyBase mem
  let ranks :=
    GroupedRanks.initial keyBase ordBase (keyBase + 2 * count) count out mem
  ⟨Fin.append keys.regs ranks.regs, mem⟩

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "P" => V * out
local notation "G" => ShrinkVertexStep.geometry step
local notation "S" => (M * (∑ c, cutCounts (2 ^ j) out step.layout c) +
  V * (out - physicalDegree (2 ^ j) out step.layout))

/-- Execute both phases from the actual gathered tape and the original physical inputs. -/
theorem exec {w slotBase descBase ordBase keyBase : ℕ} (outgoing : Bool)
    (width : (G).Motif → Supply → ℕ) (mem : ℕ → ℕ)
    (stored : ∀ (i : Fin S) (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
      NativeSlotRecord.fields step width (step.slotRow i) c)
    (motifs : ∀ i : Fin M, mem (descBase + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val)
    (gathered : ∀ i : Fin P, mem (ordBase + 2 * i.val) =
      (step.slotRow.symm (NativeChildSlotKeyRows.rows step outgoing i)).val)
    (hOut : 0 < out) (slotEnd : slotBase + S * 6 ≤ keyBase)
    (descEnd : descBase + M * 4 ≤ keyBase) (ordEnd : ordBase + 2 * P ≤ keyBase)
    (space : Fits w (keyBase + 2 * P + P)) (hArc : Fits w (arcCount n j r)) (hPos : Fits w V)
    (hSpan : Fits w (2 ^ shrinkBits j r)) (hLanes : Fits w (2 ^ r))
    (hKey : Fits w (9 * arcCount n j r * out)) :
    ∃ y, ExecWithin w code (initial n j r out P slotBase descBase ordBase keyBase mem) y
      ((7 * out + 62) * P + 4) ∧
      (∀ a : (G).PaddedSlot step.layout out,
        let ((_, port), _) := step.slotDart outgoing a
        y.mem (keyBase + 2 * P + (step.slotRow.symm a).val) =
          port.val) ∧
      ∀ l < keyBase, y.mem l = mem l := by
  let rws := NativeChildSlotKeyRows.rows step outgoing
  obtain ⟨a, keyRun, keys, framed⟩ :=
    NativeChildSlotKeyRows.exec step outgoing width mem stored motifs gathered hOut
      slotEnd descEnd ordEnd (space.of_le (Nat.le_add_right ..)) hArc hPos hSpan hLanes hKey
  let order : Fin P ≃ Fin P :=
    rws.trans (step.slotRow.symm.trans (finCongr
      (step.slotRow_count.trans (Nat.mul_right_comm _ out (2 ^ r)))))
  have payload (i : Fin P) : a.mem (ordBase + 2 * i.val) = (order i).val := by
    have old : a.mem (ordBase + 2 * i.val) = mem (ordBase + 2 * i.val) :=
      framed _ (.inl (by have := i.isLt; omega))
    exact old.trans (gathered i)
  obtain ⟨z, rankRun, ranks, rankFrame⟩ := GroupedRanks.exec order keyBase ordBase
    (keyBase + 2 * P) a.mem (le_refl _) (ordEnd.trans (by omega)) space payload
  let regs := (GroupedRanks.initial keyBase ordBase (keyBase + 2 * P) P out mem).regs
  obtain ⟨y, both, same⟩ := PlacementTable.NativeOrdered.followedBy_exec
    (regs := regs) keyRun rankRun
  refine ⟨y, both.mono ?_, ?_⟩
  · simp only [Nat.add_mul]
    omega
  rw [same]
  constructor
  · intro b
    obtain ⟨⟨pos, raw⟩, rfl⟩ := (step.groupedSlots outgoing).surjective b
    let idx := finProdFinEquiv (pos, raw)
    have index : idx.val = pos.val * out + raw.val := NativeChildSlotKeyRows.rowOffset pos raw
    have divide : idx.val / out = pos.val := by
      rw [index, Nat.mul_comm pos.val, Nat.mul_add_div hOut, Nat.div_eq_of_lt raw.isLt,
        Nat.add_zero]
    have rk := ranks idx
    change z.mem (keyBase + 2 * P + (order idx).val) = _ at rk
    have payloadEq : (order idx).val =
        (step.slotRow.symm (step.groupedSlots outgoing (pos, raw))).val :=
      by
        simp only [order, rws, idx, NativeChildSlotKeyRows.rows, Equiv.trans_apply,
          Equiv.symm_apply_apply, finCongr_apply, Fin.val_cast]
    rw [payloadEq, divide] at rk
    refine rk.trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) (step.groupedSlots_rank outgoing pos raw)
    have k (h : Fin out) : a.mem (keyBase + 2 * (pos.val * out + h.val)) =
        (step.childSlotKey outgoing (step.groupedSlots outgoing (pos, h))).val := by
      rw [← NativeChildSlotKeyRows.rowOffset pos h]
      have this := keys (finProdFinEquiv (pos, h))
      change a.mem (keyBase + 2 * (finProdFinEquiv (pos, h)).val) = _ at this
      simpa only [NativeChildSlotKeyRows.rows, Equiv.trans_apply, Equiv.symm_apply_apply] using this
    rw [show keyBase + 2 * (pos.val * out) + 2 * h.val =
      keyBase + 2 * (pos.val * out + h.val) by omega, index, k h, k raw]
    rfl
  · intro l less
    exact (rankFrame l (.inl (lt_of_lt_of_le less (Nat.le_add_right ..)))).trans
      (framed l (.inl less))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeGatheredSlotRanks

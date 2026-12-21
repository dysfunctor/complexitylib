/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSlotKeyRow
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGroupedCount
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSlotComparison
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSlotKeyRow
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Emit normalized keys in the native endpoint gather's row order

The gathered ordinal supplies the scratch address. The fixed group size
gives the exact endpoint position by division of the packed row index.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSlotKeyRows

open WordRAM ShrinkVertexStep Geometry SixPartyLayout PlacementTable

private abbrev localBank : Fin 23 → Fin 30 := Fin.castAdd 7
private abbrev endpoint : Fin 30 := 2
private abbrev degree : Fin 30 := 9
private abbrev rowAddr : Fin 30 := 16
private abbrev one : Fin 30 := 18
private abbrev two : Fin 30 := 19
private abbrev key : Fin 30 := localBank NativeChildSlotKeyRow.result
private abbrev cursor : Fin 30 := 23
private abbrev stop : Fin 30 := 24
private abbrev gather : Fin 30 := 25
private abbrev slots : Fin 30 := 26
private abbrev target : Fin 30 := 27
private abbrev ptr : Fin 30 := 28
private abbrev six : Fin 30 := 29

private def setup : Code .exact 30 := ram_exact[
  ptr ← cursor * two; ptr ← gather + ptr; ptr ← *ptr; rowAddr ← ptr * six;
  rowAddr ← slots + rowAddr; endpoint ← cursor / degree]

private def finish : Code .exact 30 := ram_exact[
  ptr ← cursor * two; ptr ← target + ptr; *ptr ← key; ptr ← ptr + one;
  *ptr ← cursor; cursor ← cursor + one]

private def emit : Code .exact 30 := .seq setup
  (.seq (NativeChildSlotKeyRow.code.rename localBank) finish)

/-- Follow every physical row once and emit its compact lane-zero key. -/
def code : Code .exact 30 := .loop (.lt cursor stop) emit

/-- The gather base points to the original scratch ordinal of the first gathered row. -/
@[expose] def initial (n j r out count slotBase descBase ordBase dst : ℕ) (mem : ℕ → ℕ) :
    Data 30 :=
  let child := NativeChildSlotKeyRow.initial n j r out 0 0 descBase mem
  ⟨Fin.append child.regs ![0, count, ordBase, slotBase, dst, 0, 6], mem⟩

private theorem initial_other (n j r out loc row desc : ℕ) (m₀ m₁ : ℕ → ℕ)
    (k : Fin 23) (h2 : k ≠ 2) (h16 : k ≠ 16) :
    (NativeChildSlotKeyRow.initial n j r out 0 0 desc m₀).regs k =
      (NativeChildSlotKeyRow.initial n j r out loc row desc m₁).regs k := by
  fin_cases k <;> first | rfl | exact False.elim (h2 rfl) | exact False.elim (h16 rfl)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "S" => (M * (∑ c, cutCounts (2 ^ j) out step.layout c) +
  V * (out - physicalDegree (2 ^ j) out step.layout))
local notation "G" => ShrinkVertexStep.geometry step

/-- Flat order of the groups emitted by native counting sort. -/
@[expose] def rows (outgoing : Bool) : Fin (V * out) ≃ (G).PaddedSlot step.layout out :=
  finProdFinEquiv.symm.trans (step.groupedSlots outgoing)

/-- Flat stride-two index of a group member. -/
theorem rowOffset (v : Fin V) (i : Fin out) :
    (finProdFinEquiv (v, i)).val = v.val * out + i.val := by
  change i.val + out * v.val = _
  ac_rfl

/-- The compact key tape is generated from the actual slot records, actual motif descriptors
and actual endpoint groups, preserving each source tape. -/
theorem exec {w slotBase descBase ordBase dst : ℕ} (outgoing : Bool)
    (width : (G).Motif → Supply → ℕ) (mem : ℕ → ℕ)
    (stored : ∀ (i : Fin S) (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
      NativeSlotRecord.fields step width (step.slotRow i) c)
    (motifs : ∀ i : Fin M, mem (descBase + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val)
    (gathered : ∀ i : Fin (V * out), mem (ordBase + 2 * i.val) =
      (step.slotRow.symm (rows step outgoing i)).val)
    (hOut : 0 < out) (slotEnd : slotBase + S * 6 ≤ dst) (descEnd : descBase + M * 4 ≤ dst)
    (ordEnd : ordBase + 2 * (V * out) ≤ dst) (space : Fits w (dst + 2 * (V * out)))
    (hArc : Fits w (arcCount n j r)) (hPos : Fits w V) (hSpan : Fits w (2 ^ shrinkBits j r))
    (hLanes : Fits w (2 ^ r)) (hKey : Fits w (9 * arcCount n j r * out)) :
    ∃ y, ExecWithin w code (initial n j r out (V * out) slotBase descBase ordBase dst mem) y
      (42 * (V * out) + 2) ∧
      (∀ i : Fin (V * out), y.mem (dst + 2 * i.val) =
        (step.childSlotKey outgoing (rows step outgoing i)).val) ∧
      ∀ a, a < dst ∨ dst + 2 * (V * out) ≤ a → y.mem a = mem a := by
  let x := initial n j r out (V * out) slotBase descBase ordBase dst mem
  let static (k : Fin 30) := (5 ≤ k.val ∧ k.val < 12) ∨ (17 ≤ k.val ∧ k.val < 22) ∨
    (24 ≤ k.val ∧ k.val < 28) ∨ k = six
  let C (z : Data 30) := ∀ k, static k → z.regs k = x.regs k
  let keyOf (i : Fin (V * out)) := step.childSlotKey outgoing (rows step outgoing i)
  have visit (z : Data 30) (i : Fin (V * out)) (atRow : z.regs cursor = i.val) (cfg : C z)
      (frame : ∀ a < dst, z.mem a = x.mem a) :
      ∃ y, ExecWithin w emit z y 40 ∧ y.regs cursor = i.val + 1 ∧ C y ∧
        y.mem = Function.update (Function.update z.mem (dst + 2 * i.val) (keyOf i).val)
          (dst + 2 * i.val + 1) i.val := by
    let a := rows step outgoing i
    let u := step.slotRow.symm a
    let q := finProdFinEquiv.symm i
    have eqPos : i.val / out = (step.slotGroup outgoing a).val :=
      congrArg Fin.val (step.groupedSlots_group outgoing q.1 q.2).symm
    have ix := i.isLt
    have ux := u.isLt
    have groupFits : Fits w (i.val / out) :=
      hPos.of_le (eqPos ▸ (step.slotGroup outgoing a).isLt.le)
    have offsetFit : Fits w (i.val * 2) := space.of_le (by omega)
    have ordFit : Fits w (ordBase + i.val * 2) := space.of_le (by omega)
    have scratchFit : Fits w (u.val * 6) := space.of_le (by omega)
    have rowFit : Fits w (slotBase + u.val * 6 + 3) := space.of_le (by omega)
    have rowBaseFit := rowFit.of_le (Nat.le_add_right ..)
    have ordAt : z.mem (ordBase + i.val * 2) = u.val := by
      rw [Nat.mul_comm i.val, frame _ (by omega)]
      exact gathered i
    have twoAt : z.regs two = 2 := cfg two (by decide)
    have sixAt : z.regs six = 6 := cfg six (by decide)
    have degAt : z.regs degree = out := cfg degree (by decide)
    have gatherAt : z.regs gather = ordBase := cfg gather (by decide)
    have slotsAt : z.regs slots = slotBase := cfg slots (by decide)
    obtain ⟨s, run, sMem, ep, src⟩ :
        ∃ s, ExecWithin w setup z s 6 ∧ s.mem = z.mem ∧
        s.regs endpoint = (step.slotGroup outgoing a).val ∧
        s.regs rowAddr = slotBase + u.val * 6 := by
      wram_exec [setup, atRow, twoAt, sixAt, degAt, gatherAt, slotsAt, ordAt, offsetFit, ordFit,
        scratchFit, rowBaseFit, groupFits, Nat.ne_of_gt hOut, eqPos]
      exact ⟨rfl, rfl, rfl⟩
    have keep (k : Fin 30) (hk : static k) : s.regs k = x.regs k :=
      (run.regs_eq (Code.preserves_of_preservesAllPred (P := static) (by decide) k hk)).trans
        (cfg k hk)
    have ready : NativeChildSlotKeyRow.Ready n j r out (step.slotGroup outgoing a).val
        (slotBase + u.val * 6) descBase (s.comap localBank) := by
      intro k h0 h1 h3 h4 hk
      by_cases h2 : k = 2
      · subst k
        exact ep
      by_cases h16 : k = 16
      · subst k
        exact src
      have stable : static (localBank k) := by
        change (5 ≤ k.val ∧ k.val < 12) ∨ (17 ≤ k.val ∧ k.val < 22) ∨ _
        omega
      have input : x.regs (localBank k) =
          (NativeChildSlotKeyRow.initial n j r out 0 0 descBase mem).regs k :=
        Fin.append_left ..
      exact (keep _ stable).trans (input.trans
        (initial_other n j r out _ _ descBase mem s.mem k h2 h16))
    have smem (l : ℕ) (hl : l < dst) : s.mem l = mem l :=
      (congrFun sMem _).trans (frame l hl)
    have scratch (c : Fin 6) : s.mem (slotBase + u.val * 6 + c.val) =
        NativeSlotRecord.fields step width a c := by
      have hc := c.isLt
      exact (smem _ (by omega)).trans ((stored u c).trans
        (congrArg (fun a => NativeSlotRecord.fields step width a c)
          (step.slotRow.apply_symm_apply a)))
    have descs (j : Fin M) := (smem (descBase + j.val * 4 + 2)
      (by have := j.isLt; omega)).trans (motifs j)
    obtain ⟨b, bRun, ⟨bMem, bKey⟩, _⟩ :=
      ExecWithin.rename_post (Fin.castAdd_injective 23 7)
        (NativeChildSlotKeyRow.exec step outgoing width a (s.comap localBank) ready scratch descs
          hOut rowFit (space.of_le (by omega)) hArc hPos hSpan hLanes hKey)
    have config (k : Fin 30) (hk : static k ∨ k = cursor) : b.regs k = z.regs k :=
      (run.seq bRun).regs_eq (Code.preserves_of_preservesAllPred
        (P := fun l => static l ∨ l = cursor) (by decide) k hk)
    have bIdx := (config cursor (.inr rfl)).trans atRow
    have bTwo := (config two (.inl (by decide))).trans twoAt
    have bOne : b.regs one = 1 := (config one (.inl (by decide))).trans (cfg one (by decide))
    have bTarget : b.regs target = dst :=
      (config target (.inl (by decide))).trans (cfg target (by decide))
    have bKey' : b.regs key = (keyOf i).val := bKey
    have bStore : Fits w (dst + i.val * 2) := space.of_le (by omega)
    have bNext : Fits w (dst + i.val * 2 + 1) := space.of_le (by omega)
    have bInc : Fits w (i.val + 1) := space.of_le (by omega)
    have bOld := bMem.trans sMem
    obtain ⟨y, write, idx, mem'⟩ : ∃ y, ExecWithin w finish b y 6 ∧
        y.regs cursor = i.val + 1 ∧
        y.mem = Function.update (Function.update z.mem (dst + 2 * i.val) (keyOf i).val)
          (dst + 2 * i.val + 1) i.val := by
      wram_exec [finish, bIdx, bTwo, bOne, bTarget, bKey', bStore, bNext, bInc, offsetFit, bOld]
      refine ⟨rfl, ?_⟩
      rw [Nat.mul_comm i.val 2]
      change Function.update (Function.update b.mem (dst + 2 * i.val) (keyOf i).val)
        (dst + 2 * i.val + 1) i.val = _
      rw [show b.mem = z.mem from bOld]
    have all := run.seq (bRun.seq write)
    refine ⟨y, all, idx, ?_, mem'⟩
    intro k hk
    exact (all.regs_eq (Code.preserves_of_preservesAllPred (P := static) (by decide) k hk)).trans
      (cfg k hk)
  obtain ⟨y, run, _, records, preserved⟩ :=
    scanPairs cursor stop emit (fun i => (keyOf i).val) Fin.val C x rfl
      (fun _ _ => rfl) (fun z hz => hz stop (by decide)) visit
  exact ⟨y, run, fun i => (records i).1, preserved⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildSlotKeyRows

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementScans
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRankedChildArc
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcKeyCache
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Scattering child widths and full routed darts into outgoing order

The two output columns use the same permutation of physical rows. The width pass
reads field five at stride six. The route pass reads incoming dart numbers at stride one.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildScatter

open WordRAM ShrinkVertexStep Geometry

private abbrev cursor : Fin 10 := 0
private abbrev count : Fin 10 := 1
private abbrev keys : Fin 10 := 2
private abbrev words : Fin 10 := 3
private abbrev stride : Fin 10 := 4
private abbrev dst : Fin 10 := 5
private abbrev one : Fin 10 := 6
private abbrev ptr : Fin 10 := 7
private abbrev address : Fin 10 := 8
private abbrev value : Fin 10 := 9

private def visit : Code .exact 10 :=
  ram_exact[ptr ← keys + cursor; address ← *ptr; address ← dst + address;
    ptr ← cursor * stride; ptr ← words + ptr; value ← *ptr; *address ← value;
    cursor ← cursor + one]

/-- Scatter a strided input field through a physical table of destination ordinals. -/
def code : Code .exact 10 := .loop (.lt cursor count) visit

/-- The width and routing passes differ only in their input address and stride. -/
@[expose] def initial (len keyBase wordBase delta base : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![0, len, keyBase, wordBase, delta, base, 1, 0, 0, 0], mem⟩

private theorem run {len w keyBase wordBase delta base : ℕ} (dest : Fin len ≃ Fin len)
    (f : Fin len → ℕ) (mem : ℕ → ℕ)
    (keyAt : ∀ i, mem (keyBase + i.val) = (dest i).val)
    (wordAt : ∀ i, mem (wordBase + i.val * delta) = f i)
    (keyEnd : keyBase + len ≤ base) (wordEnd : ∀ i : Fin len, wordBase + i.val * delta < base)
    (room : Fits w (base + len)) :
    ∃ y, ExecWithin w code (initial len keyBase wordBase delta base mem) y (10 * len + 2) ∧
      (∀ i, y.mem (base + (dest i).val) = f i) ∧
      ∀ k, k < base ∨ base + len ≤ k → y.mem k = mem k := by
  let x := initial len keyBase wordBase delta base mem
  let cfg (v : Data 10) := ∀ k : Fin 10, 0 < k.val ∧ k.val < 7 → v.regs k = x.regs k
  obtain ⟨y, run, _, written, frame⟩ := scatterWords (ticks := 8) cursor count visit dest f cfg x
    rfl (fun _ _ => rfl) (fun v h => h count (by decide)) (by
      intro v i cur layout before
      have arg (k : Fin 10) (hk : 0 < k.val ∧ k.val < 7 := by decide) := layout k hk
      have ka : v.regs keys = keyBase := arg keys
      have wa : v.regs words = wordBase := arg words
      have da : v.regs stride = delta := arg stride
      have ba : v.regs dst = base := arg dst
      have un : v.regs one = 1 := arg one
      have kb : keyBase + i.val < base := by have := i.isLt; omega
      have wb := wordEnd i
      have key := (before _ kb).trans (keyAt i)
      have word := (before _ wb).trans (wordAt i)
      have keyFit := room.of_le (kb.le.trans (Nat.le_add_right ..))
      have wordFit := room.of_le (wb.le.trans (Nat.le_add_right ..))
      have offset := room.of_le (show i.val * delta ≤ base + len by omega)
      have addr := room.of_le (Nat.add_le_add_left (dest i).isLt.le base)
      have succ := room.of_le (i.isLt.trans_le (Nat.le_add_left ..))
      obtain ⟨z, ex, inc, updated⟩ : ∃ z, ExecWithin w visit v z 8 ∧
          z.regs cursor = i.val + 1 ∧ z.mem = Function.update v.mem
            (base + (dest i).val) (f i) := by
        apply WP.exists_execWithin
        wram_exec [visit, cur, ka, wa, da, ba, un, key, word, keyFit, wordFit, offset, addr, succ]
        exact ⟨rfl, rfl⟩
      exact ⟨z, ex, inc, fun k hk => (ex.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun h => 0 < h.val ∧ h.val < 7) (by decide) k hk)).trans (layout k hk), updated⟩)
  exact ⟨y, run, written, frame⟩

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "U" => n * 2 ^ tagBits (2 ^ j)
local notation "S" => (bundleCount n j r * (3 * quarter (2 ^ j)) *
  (∑ c, cutCounts (2 ^ j) out step.layout c) +
  (U * 2 ^ r) * (out - physicalDegree (2 ^ j) out step.layout))
local notation "pad" => cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))

private def destination : Fin S ≃ Fin S :=
  ((step.sourceDart.trans (arcNumber _ _ _)).trans (finCongr step.slotRow_count.symm))

/-- The route pass writes the full incoming numbered dart at the outgoing dart's address. -/
theorem route_exec {w keyBase targetBase base : ℕ} (mem : ℕ → ℕ)
    (sources : ∀ i, mem (keyBase + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val)
    (targets : ∀ i, mem (targetBase + i.val) =
      (arcNumber _ _ _ (step.slotDart false (step.slotRow i))).val)
    (keyEnd : keyBase + S ≤ base) (targetEnd : targetBase + S ≤ base)
    (room : Fits w (base + S)) :
    ∃ y, ExecWithin w code (initial S keyBase targetBase 1 base mem) y (10 * S + 2) ∧
      (∀ a : Arc U out r, y.mem (base + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ (B.route a)).val) ∧
      ∀ k, k < base ∨ base + S ≤ k → y.mem k = mem k := by
  obtain ⟨y, ex, atDest, frame⟩ := run (delta := 1) (wordBase := targetBase) (destination step)
    (fun i => (arcNumber _ _ _ (step.slotDart false (step.slotRow i))).val) mem sources
    (fun i => by simpa using targets i) keyEnd (fun i => by have := i.isLt; omega) room
  refine ⟨y, ex, fun a => ?_, frame⟩
  have h := atDest (step.sourceDart.symm a)
  change y.mem (base + (arcNumber _ _ _ (step.sourceDart (step.sourceDart.symm a))).val) = _ at h
  rwa [Equiv.apply_symm_apply, ← step.route_from_sourceRow] at h

/-- The width pass reads the sixth word of the exact stored physical record. -/
theorem width_exec {K : Type} [CommSemiring K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    {w keyBase slotBase base : ℕ} (mem : ℕ → ℕ)
    (sources : ∀ i, mem (keyBase + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val)
    (widths : ∀ i, mem (slotBase + i.val * 6 + 5) =
      NativeSlotRecord.fields step term.width (step.slotRow i) 5)
    (keyEnd : keyBase + S ≤ base) (slotEnd : slotBase + S * 6 ≤ base)
    (room : Fits w (base + S)) :
    ∃ y, ExecWithin w code (initial S keyBase (slotBase + 5) 6 base mem) y (10 * S + 2) ∧
      (∀ a : Arc U out r, y.mem (base + (arcNumber _ _ _ a).val) =
        (step.outputNumbering.network term.network).width a) ∧
      ∀ k, k < base ∨ base + S ≤ k → y.mem k = mem k := by
  obtain ⟨y, ex, atDest, frame⟩ := run (delta := 6) (wordBase := slotBase + 5) (destination step)
    (fun i => NativeSlotRecord.fields step term.width (step.slotRow i) 5) mem sources
    (fun i => by simpa only [Nat.add_right_comm slotBase 5] using widths i)
    keyEnd (fun i => by have := i.isLt; omega) room
  refine ⟨y, ex, fun a => ?_, frame⟩
  have h := atDest (step.sourceDart.symm a)
  change y.mem (base + (arcNumber _ _ _ (step.sourceDart (step.sourceDart.symm a))).val) = _ at h
  rwa [Equiv.apply_symm_apply, step.width_from_sourceRow N term] at h

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildScatter

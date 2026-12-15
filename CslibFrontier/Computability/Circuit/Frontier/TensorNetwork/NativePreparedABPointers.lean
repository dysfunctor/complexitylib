/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABBundle
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDScatter
public import CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDScatter
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# The exact A/B slice pointer at every actual motif

The motif ordinal determines its parent bundle. The admitted descriptor
contains the exclusive start of the balanced A/B slice. Combine the fixed
bundle-side stride and the descriptor to place both original pointers.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedABPointers

open WordRAM Geometry SixPartyLayout PlacementTable
open WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

private abbrev index : Fin 15 := 0
private abbrev pieces : Fin 15 := 1
private abbrev pitch : Fin 15 := 2
private abbrev payload : Fin 15 := 3
private abbrev descriptors : Fin 15 := 4
private abbrev two : Fin 15 := 5
private abbrev four : Fin 15 := 6
private abbrev motif : Fin 15 := 7
private abbrev side : Fin 15 := 8
private abbrev bundle : Fin 15 := 9
private abbrev ptr : Fin 15 := 10
private abbrev offset : Fin 15 := 11
private abbrev result : Fin 15 := 12

private def scalar : Code .exact 15 := ram_exact[
  motif ← index / two; side ← index % two; bundle ← motif / pieces;
  ptr ← bundle * two; ptr ← ptr + side; ptr ← ptr * pitch; result ← payload + ptr;
  ptr ← motif * four; ptr ← descriptors + ptr; offset ← *ptr; result ← result + offset]

private def params (p stride base desc i : ℕ) : Fin 15 → ℕ :=
  ![i, p, stride, base, desc, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The A or B demand column in its actual fixed party ROM. -/
def column (layout outgoing : Bool) : Fin 32 :=
  (PartyRecordOrder.column layout).symm ⟨abParty outgoing, .inr (.inl ())⟩

/-- The two A/B demand fields have different original columns. -/
theorem column_injective (layout : Bool) : Function.Injective (column layout) := by
  intro a b h
  have parties := congrArg Sigma.fst ((PartyRecordOrder.column layout).symm.injective h)
  cases a <;> cases b <;> simp [abParty] at parties ⊢

/-- Actual physical pointer into the sibling thick concatenations. -/
def pointer (p stride base desc : ℕ) (mem : ℕ → ℕ) (i : ℕ) (outgoing : Bool) : ℕ :=
  base + (2 * (i / p) + outgoing.toNat) * stride + mem (desc + i * 4)

/-- First emit the compact pair bank, then scatter to the two actual party columns. -/
def code : Code .exact 48 :=
  NativeOrdered.followedBy (OutputTape.loop scalar index result) NativePreparedCDScatter.code

/-- Runtime bases, common bundle shape and the two actual A/B columns. -/
def initial (layout : Bool) (p stride base desc compact raw motifs : ℕ) (mem : ℕ → ℕ) : Data 48 :=
  NativeOrdered.banks (OutputTape.initial (params p stride base desc 0) index compact
    (motifs * 2) mem)
    (NativePreparedCDScatter.initialColumns (column layout) motifs compact raw mem).regs

private theorem scalar_exec {w bundles p stride base desc : ℕ} (i : Fin (bundles * p * 2))
    (mem : ℕ → ℕ) (fitDesc : Fits w (desc + (bundles * p) * 4))
    (fitBase : Fits w (base + (2 * bundles) * stride)) (unit : Fits w 2) (pPos : 0 < p)
    (offsetFit : ∀ m < bundles * p, mem (desc + m * 4) ≤ stride) :
    ∃ y, ExecWithin w scalar
        ⟨Function.update (params p stride base desc 0) index i.val, mem⟩ y 11 ∧
      y.mem = mem ∧ y.regs result =
        pointer p stride base desc mem (i.val / 2) (decide (i.val % 2 = 1)) := by
  let m := i.val / 2
  let b := m / p
  let s := i.val % 2
  have mLt : m < bundles * p := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 i.isLt
  have bLt : b < bundles := (Nat.div_lt_iff_lt_mul pPos).2 mLt
  have sLt : s < 2 := Nat.mod_lt _ (by decide)
  have bit : (decide (s = 1)).toNat = s := by
    by_cases h : s = 1
    · simp [h]
    · simp [h]
      omega
  have sFit := unit.of_le sLt.le
  have dFit : Fits w (desc + m * 4) := fitDesc.of_le (by omega)
  have m4 : Fits w (m * 4) := dFit.of_le (Nat.le_add_left ..)
  have mFit := m4.of_le (Nat.le_mul_of_pos_right _ (by decide : 0 < 4))
  have sideLt : b * 2 + s < 2 * bundles := by omega
  have bFit : Fits w b := mFit.of_le (Nat.div_le_self ..)
  have sideFit : Fits w (b * 2 + s) := fitDesc.of_le (by
    have groups := Nat.le_mul_of_pos_right bundles pPos
    omega)
  have pairFit : Fits w (b * 2) := sideFit.of_le (Nat.le_add_right ..)
  have block := Nat.mul_le_mul_right stride sideLt.le
  have addFit := fitBase.of_le (Nat.add_le_add_left block _)
  have offsetRoom := offsetFit m mLt
  have endpoint : Fits w (base + (b * 2 + s) * stride + mem (desc + m * 4)) := by
    apply fitBase.of_le
    calc
      _ ≤ base + (b * 2 + s) * stride + stride := Nat.add_le_add_left offsetRoom _
      _ = base + (b * 2 + s + 1) * stride := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ sideLt) _
  apply WP.exists_execWithin
  have offFit : Fits w ((b * 2 + s) * stride) := addFit.of_le (Nat.le_add_left ..)
  wram_exec [scalar, params, index, pieces, pitch, payload, descriptors, two, four, Matrix.cons_val,
    Function.update_self, Function.update_of_ne, pPos, mFit, bFit, sFit, pairFit,
    sideFit, offFit, addFit, m4, dFit, endpoint, m, b, s]
  refine ⟨rfl, ?_⟩
  change base + (b * 2 + s) * stride + mem (desc + m * 4) =
    base + (2 * b + (decide (s = 1)).toNat) * stride + mem (desc + m * 4)
  rw [bit, Nat.mul_comm b 2]

/-- Produce both prepared slice pointers for every motif and preserve all other party cells. -/
theorem exec {w bundles p stride base desc compact raw : ℕ} (layout : Bool) (mem : ℕ → ℕ)
    (descBefore : desc + (bundles * p) * 4 ≤ compact)
    (compactBefore : compact + (bundles * p) * 2 ≤ raw)
    (fitRaw : Fits w (raw + (bundles * p) * 32))
    (fitBase : Fits w (base + (2 * bundles) * stride))
    (unit : Fits w 2) (pPos : 0 < p)
    (offsetFit : ∀ i < bundles * p, mem (desc + i * 4) ≤ stride) :
    ∃ y, ExecWithin w code (initial layout p stride base desc compact raw (bundles * p) mem) y
        (78 * (bundles * p) + 4) ∧
      (∀ (i : Fin (bundles * p)) (outgoing : Bool),
        y.mem (NativePreparedCDScatter.locationFor raw (column layout) i.val outgoing) =
          pointer p stride base desc mem i.val outgoing) ∧
      ∀ a, (a < compact ∨ compact + (bundles * p) * 2 ≤ a) →
        (∀ (i : Fin (bundles * p)) (outgoing : Bool),
          a ≠ NativePreparedCDScatter.locationFor raw (column layout) i.val outgoing) →
        y.mem a = mem a := by
  let total := bundles * p * 2
  have cFit : Fits w (compact + total) :=
    fitRaw.of_le (compactBefore.trans (Nat.le_add_right ..))
  have dFit := cFit.of_le (descBefore.trans (Nat.le_add_right ..))
  obtain ⟨a, run, pairs, frameA⟩ := OutputTape.loop_pairs_exec (ticks := 11) scalar
    (params p stride base desc 0) index result compact (bundles * p) mem
    (fun i => pointer p stride base desc mem i.val) (by
      intro next i hold
      have kept (j : ℕ) (hj : j < bundles * p) :
          next (desc + j * 4) = mem (desc + j * 4) := hold _ (by omega)
      obtain ⟨y, run, same, hit⟩ := scalar_exec i next dFit fitBase unit pPos
        (fun j hj => (kept j hj).trans_le (offsetFit j hj))
      refine ⟨y, run, same, hit.trans ?_⟩
      dsimp only [pointer]
      rw [kept _ (by omega)]) cFit
  obtain ⟨b, scatter, out, frameB⟩ := NativePreparedCDScatter.execColumns (column layout)
    (column_injective layout) _ a.mem pairs compactBefore fitRaw
  obtain ⟨y, totalRun, final⟩ := NativeOrdered.followedBy_exec run scatter
  refine ⟨y, totalRun.mono (by dsimp [total]; omega), ?_, ?_⟩
  · rw [final]
    exact out
  · intro addr safe apart
    rw [final, frameB addr apart, frameA addr safe]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedABPointers

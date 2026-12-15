/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABGatherRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABPointers
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABLevel
import all CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape

/-!
# One native program for the actual A/B party input bank

Pack both sides of every real thick bundle, then store all balanced slice
pointers in the existing party raw pointer bank. The old assignment and
every non-A/B party entry are preserved.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedABAssembly

open WordRAM Geometry SixPartyLayout NativeMotifInput PlacementTable

/-- Both level-wide passes run as one fixed program. -/
def code : Code .exact 146 :=
  NativeOrdered.followedBy NativePreparedABLevel.code NativePreparedABPointers.code

/-- Runtime descriptors, actual old input tables, the two scratch bands and the persistent tape. -/
def initial (T : NativePreparedCDRawLookup.Arrays)
    (j r bundles ord rows base cap desc compact raw : ℕ)
    (layout : Bool) (mem : ℕ → ℕ) : Data 146 :=
  let p := 3 * quarter (2 ^ j)
  NativeOrdered.banks (NativePreparedABLevel.initial T j r bundles ord rows base cap mem)
    (NativePreparedABPointers.initial layout p cap base desc compact raw (bundles * p) mem).regs

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Q" => quarter D
local notation "P" => 3 * Q
local notation "Bundles" => bundleCount n j r
local notation "Motifs" => Bundles * P
local notation "OldArc" => Arc n (2 ^ j) (shrinkBits j r)

/-- Write the stock A/B pointers after an actual level producer on the same memory. -/
theorem exec_after_level {w ord rows base cap desc compact raw prefixTime : ℕ}
    (levelCode : Code .exact 98) (levelRegs : Fin 98 → ℕ)
    (T : NativePreparedCDRawLookup.Arrays)
    (words : (a : OldArc) → Bool → BitString (N.width a)) (mem : ℕ → ℕ)
    (before : NativePreparedABLevel.Before T n j r ord rows)
    (descBefore : desc + Motifs * 4 ≤ rows) (rowsBefore : rows + 3 * Q ≤ base)
    (baseBefore : base + (2 * Bundles) * cap ≤ compact)
    (compactBefore : compact + Motifs * 2 ≤ raw)
    (room : Fits w (raw + Motifs * 32)) (small : Fits w 2) (positive : 0 < P)
    (extent : ∀ b : Fin Bundles, (step.abBundleTape N b).extent ≤ cap)
    (reads : ∀ (a : OldArc) (outgoing : Bool) (i : Fin (N.width a)),
      mem (NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem a + i.val) =
        (words a outgoing i).toNat)
    (rawBefore : ∀ (a : OldArc) (outgoing : Bool),
      NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem a + N.width a ≤ rows)
    (offsets : ∀ i < Motifs, mem (desc + i * 4) ≤ cap)
    (level : ∃ a, ExecWithin w levelCode ⟨levelRegs, mem⟩ a prefixTime ∧
      step.RawABBundleImage N words base cap a.mem ∧
      ∀ a', (a' < rows ∨ rows + 3 * Q ≤ a') →
        (a' < base ∨ base + (2 * Bundles) * cap ≤ a') → a.mem a' = mem a') :
    ∃ y, ExecWithin w (NativeOrdered.followedBy levelCode NativePreparedABPointers.code)
        (NativeOrdered.banks ⟨levelRegs, mem⟩
          (NativePreparedABPointers.initial step.layout P cap base desc compact raw
            Motifs mem).regs)
        y (prefixTime + (78 * Motifs + 4)) ∧
      step.RawABBundleLinked N T base cap y.mem ∧
      step.RawABPointerImage desc base cap raw y.mem ∧
      (∀ a < rows, y.mem a = mem a) ∧
      ∀ a, (a < rows ∨ rows + 3 * Q ≤ a) →
        (a < base ∨ base + (2 * Bundles) * cap ≤ a) →
        (a < compact ∨ compact + Motifs * 2 ≤ a) →
        (∀ (i : Fin Motifs) (outgoing : Bool),
          a ≠ NativePreparedCDScatter.locationFor raw
            (NativePreparedABPointers.column step.layout) i.val outgoing) →
        y.mem a = mem a := by
  have rawLe : compact ≤ raw := (Nat.le_add_right ..).trans compactBefore
  have capFit : Fits w (base + (2 * Bundles) * cap) :=
    room.of_le (baseBefore.trans (rawLe.trans (Nat.le_add_right ..)))
  obtain ⟨a, assemble, bankA, frameA⟩ := level
  have frameALow (s : ℕ) (h : s < rows) : a.mem s = mem s :=
    frameA s (.inl h) (.inl (by omega))
  have offsets' (i : ℕ) (hi : i < Motifs) : a.mem (desc + i * 4) ≤ cap :=
    (frameALow _ (by omega)).trans_le (offsets i hi)
  obtain ⟨b, write, bankB, frameB⟩ := NativePreparedABPointers.exec step.layout a.mem
    (by omega : desc + Motifs * 4 ≤ compact) compactBefore room capFit small positive offsets'
  obtain ⟨y, all, yMem⟩ := NativeOrdered.followedBy_exec assemble write
  have belowRaw (s : ℕ) (h : s < raw) (i : Fin Motifs) (outgoing : Bool) :
      s ≠ NativePreparedCDScatter.locationFor raw (NativePreparedABPointers.column step.layout)
        i.val outgoing := by
    unfold NativePreparedCDScatter.locationFor
    omega
  have belowCompact (s : ℕ) (h : s < compact) : y.mem s = a.mem s := by
    rw [yMem, frameB s (.inl h) (belowRaw s (h.trans_le rawLe))]
  have oldFrame (s : ℕ) (h : s < rows) : y.mem s = mem s :=
    (belowCompact s (by omega)).trans (frameALow s h)
  have full : step.RawABBundleImage N words base cap y.mem := by
    intro b outgoing i
    rw [belowCompact]
    · exact bankA b outgoing i
    · exact ((Nat.add_lt_add_left i.isLt _).trans_le
        (abBundleBase_end_le base b outgoing (extent b))).trans_le baseBefore
  have oldReads (a : OldArc) (outgoing : Bool) (i : Fin (N.width a)) :
      y.mem (NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) y.mem a + i.val) =
        (words a outgoing i).toNat :=
    (NativePreparedABGatherRows.rawBit_of_prefix before.hidden oldFrame
      (rawBefore a outgoing) i).trans (reads a outgoing i)
  have links := RawABBundleLinked.of_words step N T words base cap y.mem full oldReads
  have pointers : step.RawABPointerImage desc base cap raw y.mem := by
    apply RawABPointerImage.of_frame step (limit := compact) (by omega) belowCompact
    intro i outgoing
    rw [yMem]
    exact bankB i outgoing
  refine ⟨y, all, links, pointers, oldFrame, ?_⟩
  intro addr rowGap baseGap ptrGap other
  rw [yMem, frameB addr ptrGap other, frameA addr rowGap baseGap]

/-- Physically produce both complete raw A/B input tapes and the exact party slice pointers. -/
theorem exec {w ord rows base cap desc compact raw : ℕ} (T : NativePreparedCDRawLookup.Arrays)
    (words : (a : OldArc) → Bool → BitString (N.width a)) (mem : ℕ → ℕ)
    (before : NativePreparedABLevel.Before T n j r ord rows)
    (descBefore : desc + Motifs * 4 ≤ rows) (rowsBefore : rows + 3 * Q ≤ base)
    (baseBefore : base + (2 * Bundles) * cap ≤ compact)
    (compactBefore : compact + Motifs * 2 ≤ raw)
    (room : Fits w (raw + Motifs * 32)) (small : Fits w 2) (indexFit : Fits w (2 * Bundles))
    (positive : 0 < P)
    (extent : ∀ b : Fin Bundles, (step.abBundleTape N b).extent ≤ cap)
    (orderedAt : ∀ (b : Fin Bundles) (k : Fin (bundleStride j)),
      mem (ord + (b.val * bundleStride j + k.val)) = Fin.val (Subtype.val (step.orderedAt b k)))
    (routes : ∀ a, mem (T.routes + (arcNumber n D (shrinkBits j r) a).val) =
      (arcNumber n D (shrinkBits j r) (A.route a)).val)
    (widths : ∀ a, mem (T.widths + (arcNumber n D (shrinkBits j r) a).val) = N.width a)
    (reads : ∀ (a : OldArc) (outgoing : Bool) (i : Fin (N.width a)),
      mem (NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem a + i.val) =
        (words a outgoing i).toNat)
    (rawBefore : ∀ (a : OldArc) (outgoing : Bool),
      NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem a + N.width a ≤ rows)
    (offsets : ∀ i < Motifs, mem (desc + i * 4) ≤ cap) :
    ∃ y, ExecWithin w code
      (initial T j r Bundles ord rows base cap desc compact raw step.layout mem) y
        ((7 * cap + 62 * Q + 59) * (2 * Bundles) + 2 + (78 * Motifs + 4)) ∧
      step.RawABBundleLinked N T base cap y.mem ∧
      step.RawABPointerImage desc base cap raw y.mem ∧
      (∀ a < rows, y.mem a = mem a) ∧
      ∀ a, (a < rows ∨ rows + 3 * Q ≤ a) →
        (a < base ∨ base + (2 * Bundles) * cap ≤ a) →
        (a < compact ∨ compact + Motifs * 2 ≤ a) →
        (∀ (i : Fin Motifs) (outgoing : Bool),
          a ≠ NativePreparedCDScatter.locationFor raw
            (NativePreparedABPointers.column step.layout) i.val outgoing) →
        y.mem a = mem a := by
  have rawLe : compact ≤ raw := (Nat.le_add_right ..).trans compactBefore
  have capFit : Fits w (base + (2 * Bundles) * cap) :=
    room.of_le (baseBefore.trans (rawLe.trans (Nat.le_add_right ..)))
  exact exec_after_level step N NativePreparedABLevel.code
    (NativePreparedABLevel.initial T j r Bundles ord rows base cap mem).regs T words mem before
    descBefore rowsBefore baseBefore compactBefore room small positive extent reads rawBefore
    offsets
    (NativePreparedABLevel.exec step N T words mem before rowsBefore capFit small indexFit extent
      orderedAt routes widths reads rawBefore)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedABAssembly

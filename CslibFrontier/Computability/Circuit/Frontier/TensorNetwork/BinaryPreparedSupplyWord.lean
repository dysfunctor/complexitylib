/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRetainedSource
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABRawDemand
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors

/-!
# The canonical retained word shared by both incident supply records

Retained arguments gather the same ordered subdivisions under the actual
outgoing child arc numbering. Their raw value is independent of the incident
party, relocated owner, and absorbed assignment.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM TerminalRecordGather

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "child" => step.outputNumbering.network term.network
local notation "Arcs" => Arc (n * 2 ^ tagBits (2 ^ j)) out r

variable (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))
  (m : step.geometry.Motif) (e : Shared step.layout)

local notation "P" => keptCount (2 ^ j) out step.layout e.val
local notation "W" => term.width m e.val
local notation "sizes" => Fin.balancedBlockSize W P

/-- The subdivision's exact numbered outgoing child arc. -/
def retainedRawArc (i : Fin P) : Arcs :=
  step.outputNumbering.edges (.inl ⟨e.val, m, i⟩)

/-- The actual child assignment, read at one retained subdivision. -/
def retainedRawPiece (i : Fin P) : BitString (sizes i) :=
  let w := term.network.width
  ((Equiv.piCongrLeft' (fun a => BitString (w a)) step.outputNumbering.edges).symm bits)
    (.inl ⟨e.val, m, i⟩)

/-- The canonical concatenated unpadded value of the retained original supply. -/
def retainedRawWord : BitString W :=
  (sliceAtWidth sizes (Fin.sum_balancedBlockSize W (term.kept_pos e))).symm
    (step.retainedRawPiece N term bits m e)

/-- The subdivision value is the exact dependent bit word of the numbered child arc. -/
theorem retainedRawPiece_eq (i : Fin P) :
    (⟨sizes i, step.retainedRawPiece N term bits m e i⟩ : PreparedWord) =
      ⟨(child).width (step.retainedRawArc m e i), bits (step.retainedRawArc m e i)⟩ :=
  numberedWord_eq step.outputNumbering.edges term.network.width bits (.inl ⟨e.val, m, i⟩)

/-- Reading a numbered child word supplies the bits of its retained piece. -/
theorem retainedRawPiece_read (i : Fin P) (get : ℕ → ℕ)
    (read : ∀ b : Fin ((child).width (step.retainedRawArc m e i)),
      get b.val = (bits (step.retainedRawArc m e i) b).toNat) :
    ∀ b : Fin (sizes i), get b.val = (step.retainedRawPiece N term bits m e i b).toNat :=
  Eq.mpr (congrArg (fun z : PreparedWord => ∀ b : Fin z.fst, get b.val = (z.snd b).toNat)
    (step.retainedRawPiece_eq N term bits m e i)) read

/-- The same global retained word is consumed at either actual incident map. -/
theorem preparedMapSupply_retainedRaw (v : Fin Nodes × BitString r)
    (h : step.PreparedHidden N term v) (localMap : step.geometry.LocalMap step.layout
      (step.outputNumbering.nodes.symm v))
    (s : Incident localMap.party) (kept : firstGroup s.val ≠ step.layout) :
    step.preparedMapSupply N term v h bits localMap s =
      step.retainedRawWord N term bits localMap.motif ⟨s.val, kept⟩ := by
  let e : Shared step.layout := ⟨s.val, kept⟩
  let count := keptCount (2 ^ j) out step.layout s.val
  let widths := Fin.balancedBlockSize (term.width localMap.motif s.val) count
  let split := sliceAtWidth widths (Fin.sum_balancedBlockSize _ (term.kept_pos e))
  apply split.injective
  funext i
  have cut := step.geometry.localMapInput_mapPiece (cyclicTag (tagNumbers (tagBits (2 ^ j))))
    (step.outputNumbering.nodes.symm v) localMap s i term.width term.kept_pos
    (step.packedArguments term v bits) h.2
  change split (step.preparedMapSupply N term v h bits localMap s) i =
    step.packedArguments term v bits (step.geometry.mapPiece _ _ localMap s i) at cut
  rw [cut]
  exact (congrFun (split.apply_symm_apply (step.retainedRawPiece N term bits localMap.motif e))
    i).symm

/-- Gather one complete retained supply into its raw interval from the actual numbered child
assignment. The argument rows may be reused by either incident party. -/
theorem retainedRawWord_exec {w rows dst childRaw : ℕ} (mem : ℕ → ℕ)
    (rowImage : RowImage (⟨Equiv.refl _, sizes⟩ : FieldTape (Fin P) P) rows dst mem
      (fun i => mem (childRaw + (arcNumber _ _ _ (step.retainedRawArc m e i)).val)))
    (childRead : ∀ (i : Fin P) (b : Fin ((child).width (step.retainedRawArc m e i))),
      mem (mem (childRaw + (arcNumber _ _ _ (step.retainedRawArc m e i)).val) + b.val) =
        (bits (step.retainedRawArc m e i) b).toNat)
    (one : Fits w 1) (fit : Fits w (dst + W)) :
    ∃ y, ExecWithin w TerminalRecordGather.code (TerminalRecordGather.initial rows P mem) y
      (7 * W + 13 * P + 2) ∧
      (∀ b : Fin W, y.mem (dst + b.val) = (step.retainedRawWord N term bits m e b).toNat) ∧
      ∀ a, a < dst ∨ dst + W ≤ a → y.mem a = mem a := by
  let layout : FieldTape (Fin P) P := ⟨Equiv.refl _, sizes⟩
  have extent : layout.extent = W := Fin.sum_balancedBlockSize _ (term.kept_pos e)
  have read (i : Fin P) := step.retainedRawPiece_read N term bits m e i
    (fun b => mem (mem (childRaw + (arcNumber _ _ _ (step.retainedRawArc m e i)).val) + b))
    (childRead i)
  obtain ⟨y, run, fields, frame⟩ := gatherPacked_exec layout (step.retainedRawPiece N term bits m e)
    mem (fun i => mem (childRaw + (arcNumber _ _ _ (step.retainedRawArc m e i)).val))
    rowImage read one (extent.symm ▸ fit)
  refine ⟨y, ?_, ?_, fun a h => frame a (extent.symm ▸ h)⟩
  · simpa only [extent] using run
  · intro b
    have packed : cast (congrArg BitString extent) (layout.pack (step.retainedRawPiece
        N term bits m e)) = step.retainedRawWord N term bits m e := by
      unfold retainedRawWord sliceAtWidth FieldTape.pack
      change _ = (Equiv.cast (congrArg BitString extent.symm)).symm
        ((sliceFields sizes).symm (step.retainedRawPiece N term bits m e))
      rw [Equiv.cast_symm]
      rfl
    have transport {a b : ℕ} (h : a = b) (word : BitString a) (i : Fin b) :
        (cast (congrArg BitString h) word) i = word (Fin.cast h.symm i) := by
      cases h
      rfl
    rw [← packed, transport extent]
    exact fields (Fin.cast extent.symm b)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

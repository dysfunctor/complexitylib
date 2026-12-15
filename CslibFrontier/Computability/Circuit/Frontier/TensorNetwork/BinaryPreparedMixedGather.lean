/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedRecordSupervisor
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather

/-!
# The mixed prepared sources feed the typed terminal gather

Child slots, old half-wires, padded demands, map supplies and absorbed
half-wires cover all positive-width fields. A scalar operation has no field.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open WordRAM SixPartyLayout.NativeMotifInput TerminalRecordGather

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
  {M : WidthNetwork src' dst' K} {place : V → W} {Address : W → Type}
  (eval : PreparedContraction N M place Address) (v : W) (h : eval.Hidden v)
  (bits : (a : F) → BitString (M.width a)) {count : ℕ} (order : Address v ≃ Fin count)

local notation "layout" => eval.sourceLayout v h bits order
local notation "source" => eval.sourceAddress v h bits order

/-- A writer has produced every physical source cell for this exact typed key. -/
def ReadsKey (mem : ℕ → ℕ) (key : Address v) : Prop :=
  ∀ b : Fin ((layout).lengths (order key)),
    mem ((source) (order key) + b.val) =
      eval.sourceMemory v h bits order ((source) (order key) + b.val)

/-- A write confined to one canonical field preserves the reads of every other field. -/
theorem readsKey_of_frame {mem next : ℕ → ℕ} {key other : Address v} (ne : key ≠ other)
    (existing : eval.ReadsKey v h bits order mem key)
    (frame : ∀ a, a < (source) (order other) ∨
        (source) (order other) + (layout).lengths (order other) ≤ a → next a = mem a) :
    eval.ReadsKey v h bits order next key := by
  intro b
  have diff : order key ≠ order other := fun eq => ne (order.injective eq)
  have out := destination_disjoint (layout) (3 * count) diff b
  apply Eq.trans (frame _ ?_) (existing b)
  change ¬ ((source) (order other) ≤ (source) (order key) + b.val ∧
    (source) (order key) + b.val < (source) (order other) + (layout).lengths (order other)) at out
  omega

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))
  {count : ℕ} (order : step.Records v ≃ Fin count)

local notation "eval" => step.preparedTerm N term S grid

/-- Exact readback on the five source kinds which can occupy positive-width intervals. -/
structure MixedSourceReads (mem : ℕ → ℕ) : Prop where
  /-- The numbered child departures and arrivals. -/
  child : ∀ s : Fin out ⊕ Fin out, (eval).ReadsKey v h bits order mem (.inl s)
  /-- Both endpoint records of each old vertex in this exact relocation fiber. -/
  old : ∀ u s, (eval).ReadsKey v h bits order mem (step.halfKey v u s)
  /-- The zero-padded demand field for each actual map. -/
  demand : ∀ m, (eval).ReadsKey v h bits order mem (step.partyKey v m (.inr (.inl ())))
  /-- The complete supplied word at each incident map input. -/
  supply : ∀ m e, (eval).ReadsKey v h bits order mem (step.partyKey v m (.inr (.inr (.inl e))))
  /-- The absorbed field, for its actual source party. -/
  absorbed : ∀ m e, (eval).ReadsKey v h bits order mem (step.partyKey v m (.inr (.inr (.inr e))))

/-- Every numbered source interval is covered by the actual record kinds. -/
theorem mixedSource_reads (mem : ℕ → ℕ)
    (ready : step.MixedSourceReads N term S grid v h bits order mem) (key : step.Records v) :
    (eval).ReadsKey v h bits order mem key := by
  rcases key with slot | half | party
  · exact ready.child slot
  · exact ready.old half.fst half.snd
  obtain ⟨⟨p, m, key⟩, owner⟩ := party
  let map : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
    ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
  rcases key with ⟨⟩ | ⟨⟩ | e | e
  · intro bit
    let i := order (step.partyKey v map (.inl ()))
    have empty : ((eval).sourceLayout v h bits order).lengths i = 0 := by
      change ((eval).sourceWord v h bits (order.symm (order
        (step.partyKey v map (.inl ()))))).fst = 0
      rw [Equiv.symm_apply_apply]
      rfl
    exact (Fin.cast empty bit).elim0
  · exact ready.demand map
  · exact ready.supply map e
  · exact ready.absorbed map e

/-- The fixed gather reads the exact mixed sources at all typed output addresses. -/
theorem mixedSource_gather_exec {w : ℕ} (widthBase offsetBase : ℕ) (mem : ℕ → ℕ)
    (ready : step.MixedSourceReads N term S grid v h bits order mem) :
    let layout := (eval).sourceLayout v h bits order
    let words := (eval).sourceWords v h bits order
    let output := (eval).outputBase v h bits order
    (∀ i : Fin count, mem (widthBase + i.val) = layout.lengths i) →
    output + layout.extent ≤ widthBase → widthBase + count ≤ offsetBase →
    Fits w (offsetBase + count) → Fits w 1 →
    ∃ y, ExecWithin w NativePreparedDescriptors.gatherCode
        (NativePreparedDescriptors.gatherInitial widthBase offsetBase count mem) y
        (7 * layout.extent + 36 * count + 7) ∧
      (∀ (key : step.Records v) (b : Fin (layout.width key)),
        y.mem ((eval).gatheredAddress v h bits order key + b.val) = (words key b).toNat) ∧
      (∀ i : Fin count, y.mem (offsetBase + i.val) = (layout.numberedSlice i).start) ∧
      ∀ a, 3 * count ≤ a → (a < output ∨ output + layout.extent ≤ a) →
        (a < offsetBase ∨ offsetBase + count ≤ a) → y.mem a = mem a := by
  intro layout words output widths atWidths before fit one
  apply (eval).gather_prepared_exec v h bits order widthBase offsetBase mem widths ?_
    atWidths before fit one
  intro i
  have read := step.mixedSource_reads N term S grid v h bits order mem ready (order.symm i)
  unfold PreparedContraction.ReadsKey at read
  rwa [Equiv.apply_symm_apply] at read

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

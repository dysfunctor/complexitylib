/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingNumbering

/-!
# Total terminal shrinking transition before a port refresh

The child widths and routes are constructed on a decoded shrinking tape. A rejected tape
returns zero before either child numbering bank runs.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

namespace Terminal

abbrev Bank (l h : ℕ) := NativeTerminalChild.Registers l h
abbrev Size (k l h : ℕ) := Registers k + (Bank l h + Bank l h)

def state {K : Type} (k l h : ℕ) (S : ShrinkGrid K) (c : Cursor) (n j r out shapes : ℕ)
    (mem : ℕ → ℕ) : Data (Size k l h) :=
  let a := arena n j r out c.base
  let branch (b : Bool) := (NativeTerminalTransition.childInitial l h n j r out a.slots a.desc
    a.rankBase c.graph b mem).regs
  NativeOrdered.banks (initial k S c n j r out shapes mem) (Fin.append (branch false) (branch true))

def cost (C H n j r out : ℕ) (yes : Bool) :=
  let arcs := NativeDecidingSlots.arcs n j r out
  let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
  time C n j r out yes + (if yes then H * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) +
    20 * arcs + 20 else 3)

/-- Complete terminal graph outputs for the decoded member. -/
structure Image {K : Type} [Field K] {I : Type} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} (N : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r} (place : (i : I) → ShrinkVertexStep A (B i))
    {S : ShrinkGrid K} {idx : S.GuessIndex (NativeDecidingSlots.count n j r) I} {i : I}
    (child : NativeDecidingSlots.Child N place idx i) (a : Arena) (mem : ℕ → ℕ) : Prop where
  rows : Rows (place i) a child.term.width N mem
  widths : ∀ e, mem (a.widths + (arcNumber _ _ _ e).val) =
    ((place i).outputNumbering.network child.term.network).width e
  routes : ∀ e, mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ ((B i).route e)).val
  departures : NativePairedDarts.DepartureImage (place i) (a.departureBase n j r) mem

/-- Terminal execution with the verdict and graph image of the selected child. -/
def Pass (k l h C H : ℕ) (program : ℕ → ℕ → Code .exact (Size k l h)) : Prop :=
  ∀ {K I : Type} [Field K] (S : ShrinkGrid K) (c : Cursor) {n j r out shapes w : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (place : (i : I) → ShrinkVertexStep A (B i))
    (idx : S.GuessIndex (NativeDecidingSlots.count n j r) I)
    (children : ∀ i, NativeDecidingSlots.Child N place idx i) (mem : ℕ → ℕ),
  (∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
    (source.inputNetwork N).width (source.motifAt t)) →
  Inputs S c source N shapes mem → GridBounds S w →
  Arithmetic S w n j r out c.widthBound c.base → 0 < out →
  let a := arena n j r out c.base
  let words := fun (i : Fin a.motifs) (col : Fin 8) => mem (c.guesses + i.val * 8 + col.val)
  let decoded := (PayloadCodec.ofIndex idx).read words
  Fits w (a.routes + a.count) → (initial k S c n j r out shapes mem).Bounded w →
  ∃ z, ExecWithin w (program j out) (state k l h S c n j r out shapes mem) z
      (cost C H n j r out decoded.isSome) ∧
    z.regs ((result k).castAdd (Bank l h + Bank l h)) = decoded.isSome.toNat ∧
    (∀ i, decoded = some i → Image N place (children i) a z.mem) ∧
    ∀ b < c.base, z.mem b = mem b

/-- Append both numbering passes with a guard around the selected layout. The incoming
tape need only satisfy the public numeric bounds. -/
theorem exists_builder {k C : ℕ} {p : ℕ → ℕ → Code .exact (Registers k)}
    (head : NativeDecidingGraph.Pass k C p) :
    ∃ (l h H : ℕ) (program : ℕ → ℕ → Code .exact (Size k l h)),
      Pass k l h C H program := by
  obtain ⟨l, h, H, q, build⟩ := NativeTerminalChild.exists_builder
  let zero := NativeTerminalTransition.zeroReg l h
  refine ⟨l, h, H, fun j out => NativeCheckedLayout.code (p j out) (result k) (layout k) q zero, ?_⟩
  intro K I inst S c n j r out shapes w A B₀ source N B place idx children mem demands input
    grid arithmetic pos a words decoded room small
  let regs (b : Bool) := (NativeTerminalTransition.childInitial l h n j r out a.slots a.desc
    a.rankBase c.graph b mem).regs
  let P (i : I) (m : ℕ → ℕ) := (∀ e, m (a.widths + (arcNumber _ _ _ e).val) =
    ((place i).outputNumbering.network (children i).term.network).width e) ∧
    (∀ e, m (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ ((B i).route e)).val) ∧
    NativePairedDarts.DepartureImage (place i) (a.departureBase n j r) m
  have below := descriptors_before_rankBase n j r out c.base
  obtain ⟨z, joint, bit, ready, old⟩ := finish S c source N place idx children mem input zero regs
    (NativeTerminalTransition.zeroReg_eq ..) small
    (head S c source N place idx children mem demands input grid arithmetic
      (by simpa only [initial_mem] using small.2)) P (by
      intro i m bounded rows alloc held
      obtain ⟨z, run, ws, rs, departures, frame⟩ := build (slotBase := a.slots) (descBase := a.desc)
        (base := a.rankBase) (place i) N (children i).term c.graph m bounded rows.slot
        rows.motif alloc held (le_refl a.rankBase) below pos arithmetic.2.2.2.1 room
      change ExecWithin w q (NativeTerminalTransition.childInitial l h n j r out a.slots a.desc
        a.rankBase c.graph (place i).layout m) _ _ at run
      rw [NativeTerminalTransition.childInitial_with_memory l h n j r out a.slots a.desc
        a.rankBase c.graph (place i).layout mem m] at run
      exact ⟨z, run, ⟨ws, rs, departures⟩, frame⟩)
  refine ⟨z, joint.mono ?_, bit, ?_, old⟩
  · dsimp only [cost, NativeDecidingSlots.arcs]
    apply Nat.add_le_add_left
    split <;> omega
  · intro i hit
    obtain ⟨rows, ws, rs, departures⟩ := ready i hit
    exact ⟨rows, ws, rs, departures⟩

end Terminal

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

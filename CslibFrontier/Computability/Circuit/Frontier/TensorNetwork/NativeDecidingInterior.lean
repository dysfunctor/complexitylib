/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingNumbering

/-!
# Total interior shrinking transition to the next parent graph

An admitted tape builds the child's widths, routes and the public graph labels read by the
next shrinking decoder. A rejected tape skips the numbering and label programs.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

namespace Interior

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock ForbiddenRows

abbrev Bank (l h : ℕ) := NativeShrinkTransition.Suffix l h
abbrev Size (k l h : ℕ) := Registers k + (Bank l h + Bank l h)

def state {K : Type} (k l h : ℕ) (S : ShrinkGrid K) (c : Cursor) (n j next tail shapes : ℕ)
    (mem : ℕ → ℕ) : Data (Size k l h) :=
  let a := arena n j (shrinkBits next tail) (2 ^ next) c.base
  let branch (b : Bool) := (NativeShrinkTransition.childInitial l h n j next tail a.slots a.desc
    a.rankBase c.graph b mem).regs
  NativeOrdered.banks (initial k S c n j (shrinkBits next tail) (2 ^ next) shapes mem)
    (Fin.append (branch false) (branch true))

def cost (C H n j next tail : ℕ) (yes : Bool) :=
  let r := shrinkBits next tail
  let out := 2 ^ next
  let arcs := NativeDecidingSlots.arcs n j r out
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let bd := nodes * out
  let v := nodes * 2 ^ r
  time C n j r out yes + (if yes then H * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) +
    20 * arcs + 15 * bd + 18 + NativeNextLabels.time nodes next + 4 else 3)

/-- The child graph, its widths, and the frame delivered to the next shrinking decoder. -/
def Pass (k l h C H : ℕ) (program : ℕ → ℕ → Code .exact (Size k l h)) : Prop :=
  ∀ {K I : Type} [Field K] (S : ShrinkGrid K) (c : Cursor) {n j next tail out' shapes w : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
    (place : (i : I) → ShrinkVertexStep A (B i))
    {D : I → Level (n * 2 ^ tagBits (2 ^ j) * 2 ^ tagBits (2 ^ next)) out' tail}
    (nextStep : (i : I) → ShrinkVertexStep (B i) (D i))
    (idx : S.GuessIndex (NativeDecidingSlots.count n j (shrinkBits next tail)) I)
    (children : ∀ i, NativeDecidingSlots.Child N place idx i) (mem : ℕ → ℕ),
  (∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
    (source.inputNetwork N).width (source.motifAt t)) →
  Inputs S c source N shapes mem → GridBounds S w →
  let r := shrinkBits next tail
  let out := 2 ^ next
  let a := arena n j r out c.base
  let d := advance S c n j next tail
  let child := fun i => (place i).outputNumbering.network (children i).term.network
  let words := fun (i : Fin a.motifs) (col : Fin 8) => mem (c.guesses + i.val * 8 + col.val)
  let decoded := (PayloadCodec.ofIndex idx).read words
  Arithmetic S w n j r out c.widthBound c.base → Fits w d.base → Fits w (2 ^ tagBits out) →
  (initial k S c n j r out shapes mem).Bounded w →
  (∀ i e, (child i).width e ≤ d.widthBound) →
  d.guesses + NativeDecidingSlots.count (n * 2 ^ tagBits (2 ^ j)) next tail * 8 ≤ c.base →
  ∃ z, ExecWithin w (program j next) (state k l h S c n j next tail shapes mem) z
      (cost C H n j next tail decoded.isSome) ∧
    z.regs ((result k).castAdd (Bank l h + Bank l h)) = decoded.isSome.toNat ∧
    (∀ i, decoded = some i → Rows (place i) a (children i).term.width N z.mem ∧
      Inputs S d (nextStep i) (child i) shapes z.mem ∧
      (∀ e, z.mem (a.routes + (arcNumber _ _ _ e).val) =
        (arcNumber _ _ _ ((B i).route e)).val) ∧
      NativePairedDarts.DepartureImage (place i) (a.departureBase n j r) z.mem) ∧
      ∀ b < c.base, z.mem b = mem b

/-- The actual succeeding cursor is ready for the next undecided choice. -/
theorem exists_builder {k C : ℕ} {p : ℕ → ℕ → Code .exact (Registers k)}
    (head : NativeDecidingGraph.Pass k C p) :
    ∃ (l h H : ℕ) (program : ℕ → ℕ → Code .exact (Size k l h)),
      Pass k l h C H program := by
  obtain ⟨l, h, H, q, build⟩ := NativeChildGraph.exists_labeled_builder
  let zero := NativeShrinkTransition.zeroReg l h
  refine ⟨l, h, H, fun j next => NativeCheckedLayout.code (p j (2 ^ next)) (result k)
    (layout k) (q next) zero, ?_⟩
  intro K I inst S c n j next tail out' shapes w A B₀ source N B place D nextStep idx children
    mem demands input grid r out a d child words decoded arithmetic room tagFit small childBound
    guessEnd
  let regs (b : Bool) := (NativeShrinkTransition.childInitial l h n j next tail a.slots a.desc
    a.rankBase c.graph b mem).regs
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let P (i : I) (m : ℕ → ℕ) := d.graph.Allocated nodes out d.base ∧
    d.graph.Holds (nextStep i) m ∧ (∀ e, m (a.widths + (arcNumber _ _ _ e).val) =
      (child i).width e) ∧ (∀ e, m (a.routes + (arcNumber _ _ _ e).val) =
      (arcNumber _ _ _ ((B i).route e)).val) ∧
    NativePairedDarts.DepartureImage (place i) (a.departureBase n j r) m
  have below := descriptors_before_rankBase n j r out c.base
  obtain ⟨z, joint, bit, ready, old⟩ := finish S c source N place idx children mem input zero regs
    (NativeShrinkTransition.zeroReg_eq ..) small
    (head S c source N place idx children mem demands input grid arithmetic
      (by simpa only [initial_mem] using small.2)) P (by
      intro i m bounded rows alloc held
      obtain ⟨z, run, allocated, graph, _, ws, rs, departures, frame⟩ := build
        (slotBase := a.slots) (descBase := a.desc) (base := a.rankBase) (place i) (nextStep i)
        N (children i).term c.graph m bounded rows.slot
        rows.motif alloc held (le_refl a.rankBase) below room arithmetic.2.2.2.1 tagFit
      change ExecWithin w (q next) (NativeShrinkTransition.childInitial l h n j next tail a.slots
        a.desc a.rankBase c.graph (place i).layout m) _ _ at run
      rw [NativeShrinkTransition.childInitial_with_memory l h n j next tail a.slots a.desc
        a.rankBase c.graph (place i).layout mem m] at run
      exact ⟨z, run, ⟨allocated, graph, ws, rs, departures⟩, frame⟩)
  have behind := tapes_before_advance S c n j next tail
  change a.routes + a.count ≤ d.base at behind
  have original := base_before_routes n j r out c.base
  change c.base ≤ a.routes at original
  have beforeChild : c.base ≤ d.base := by omega
  refine ⟨z, joint.mono ?_, bit, ?_, old⟩
  · dsimp only [cost, NativeDecidingSlots.arcs]
    apply Nat.add_le_add_left
    split <;> omega
  · intro i hit
    obtain ⟨rows, allocated, graph, ws, rs, departures⟩ := ready i hit
    refine ⟨rows, ⟨allocated, graph, ?_, ws, childBound i, guessEnd.trans beforeChild,
      input.shapesEnd.trans beforeChild, ?_⟩, rs, departures⟩
    · change a.routes ≤ d.base
      omega
    · intro dir
      have h := (dir .ab).isLt
      have h' := (dir .cd).isLt
      have span := Nat.mul_le_mul_right (S.resolution + 1) h
      rw [Nat.succ_mul] at span
      have endAt := input.shapesEnd
      apply (old _ ?_).trans (input.shapesAt dir)
      omega

end Interior

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

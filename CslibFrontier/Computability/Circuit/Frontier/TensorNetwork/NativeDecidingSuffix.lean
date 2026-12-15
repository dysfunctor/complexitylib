/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingInterior
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Running a shrinking suffix at the decoded child

The next program and its initial register words are fixed before the first decision. Its input
graph and its tape interpretation depend on the first decoded child. The combined execution
retains the first child's records even after the suffix writes its own graph.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

namespace Interior

/-- A native interior step composes with an arbitrary suffix deciding its own dependent
history. Both failure paths have a verdict and protect the original input memory. -/
theorem with_suffix {k l h C H s u : ℕ} {p : ℕ → ℕ → Code .exact (Size k l h)}
    (inside : Pass k l h C H p) {q : Code .exact s} (zero answer : Fin s) (regs : Fin s → ℕ)
    (zeroAt : regs zero = 0) {K I : Type} [Field K] (S : ShrinkGrid K) (c : Cursor)
    {n j next tail out' shapes w rest : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
    (place : (i : I) → ShrinkVertexStep A (B i))
    {D : I → Level (n * 2 ^ tagBits (2 ^ j) * 2 ^ tagBits (2 ^ next)) out' tail}
    (nextStep : (i : I) → ShrinkVertexStep (B i) (D i))
    (idx : S.GuessIndex (NativeDecidingSlots.count n j (shrinkBits next tail)) I)
    (children : ∀ i, NativeDecidingSlots.Child N place idx i)
    {J : I → Type} (codec : ∀ i, PayloadCodec rest (J i)) (mem : ℕ → ℕ)
    (demands : ∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
      (source.inputNetwork N).width (source.motifAt t))
    (input : Inputs S c source N shapes mem) (grid : GridBounds S w)
    (accepted : Sigma J → (ℕ → ℕ) → Prop) :
    let r := shrinkBits next tail
    let out := 2 ^ next
    let a := arena n j r out c.base
    let d := advance S c n j next tail
    let child := fun i => (place i).outputNumbering.network (children i).term.network
    let head := (PayloadCodec.ofIndex idx).read (NativeCheckedTape.words a.motifs c.guesses mem)
    let whole := ((PayloadCodec.ofIndex idx).append codec).read
      (NativeCheckedTape.words (a.motifs + rest) c.guesses mem)
    let x := state k l h S c n j next tail shapes mem
    let flag := (result k).castAdd (Bank l h + Bank l h)
    Arithmetic S w n j r out c.widthBound c.base → Fits w d.base → Fits w (2 ^ tagBits out) →
    x.Bounded w → (∀ i e, (child i).width e ≤ d.widthBound) →
    NativeDecidingSlots.count (n * 2 ^ tagBits (2 ^ j)) next tail ≤ rest →
    c.guesses + (a.motifs + rest) * 8 ≤ c.base →
    (∀ i (m : ℕ → ℕ), Inputs S d (nextStep i) (child i) shapes m → (∀ v, Fits w (m v)) →
      let decoded := (codec i).read (NativeCheckedTape.words rest d.guesses m)
      ∃ z, ExecWithin w q ⟨regs, m⟩ z u ∧ z.regs answer = decoded.isSome.toNat ∧
        (∀ b < d.base, z.mem b = m b) ∧ ∀ v, decoded = some v → accepted ⟨i, v⟩ z.mem) →
    ∃ z, ExecWithin w (NativeCheckedChoice.code (p j next) flag q zero answer)
        (NativeOrdered.banks x regs) z (cost C H n j next tail head.isSome +
          (if head.isSome then u + 2 else 3)) ∧
      z.regs (flag.castAdd s) = whole.isSome.toNat ∧ (∀ b < c.base, z.mem b = mem b) ∧
      ∀ v, whole = some v → Rows (place v.1) a (children v.1).term.width N z.mem ∧
        ChildTapes (place v.1) a (child v.1).width z.mem ∧
        accepted v z.mem := by
  intro r out a d child head whole x flag arith space tag small widths nextSize endGuess suffix
  have ptr : d.guesses = c.guesses + a.motifs * 8 := rfl
  obtain ⟨y, run, bit, ready, old⟩ := inside S c source N place nextStep idx children mem
    demands input grid arith space tag (bounded_left small) widths (by
      change d.guesses + _ ≤ c.base
      rw [ptr]
      omega)
  have bound := (run.bounded small).2
  have lim := tapes_before_advance S c n j next tail
  change a.routes + a.count ≤ d.base at lim
  have low := base_before_routes n j r out c.base
  change c.base ≤ a.routes at low
  refine NativeCheckedTape.exec (q := q) (u := u) (PayloadCodec.ofIndex idx) codec flag zero
    answer regs zeroAt run bit (fun addr _ lt => old addr (lt.trans_le endGuess))
    (fun m => ∀ b < c.base, m b = mem b) old
    (fun v m => Rows (place v.1) a (children v.1).term.width N m ∧
      ChildTapes (place v.1) a (child v.1).width m ∧ accepted v m) ?_
  intro i hit
  obtain ⟨rows, graph, routes, departures⟩ := ready i hit
  obtain ⟨z, suffixRun, suffixBit, frame, success⟩ := suffix i y.mem graph bound
  refine ⟨z, suffixRun, suffixBit, fun b hb => (frame b (by omega)).trans (old b hb), ?_⟩
  intro v decoded
  have childTapes : ChildTapes (place i) a (child i).width y.mem :=
    ⟨graph.widthAt, routes, departure_before_widths .., departures⟩
  have keep (b) (hb : b < a.routes + a.count) := frame b (hb.trans_le lim)
  exact ⟨rows.of_tape_frame keep, childTapes.of_frame rfl le_rfl keep, success v decoded⟩

end Interior

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingGraph
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedLayout

/-!
# Extend a physical shrinking decision by the selected numbering program

The terminal and interior numbering programs share the layout dispatch and the framing
of the parent records. Both run only when a complete row assignment was decoded.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

/-- All placements out of a numbered parent use its canonical geometry. -/
theorem holds_other {n j r out out' : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {B' : Level (n * 2 ^ tagBits (2 ^ j)) out' r}
    {T : Tables} {source : ShrinkVertexStep A B} (chosen : ShrinkVertexStep A B')
    {mem : ℕ → ℕ} (held : T.Holds source mem) : T.Holds chosen mem := by
  have eq := chosen.canonical.trans source.canonical.symm
  exact ⟨fun x => (eq ▸ held.color x), fun x => (eq ▸ held.offset x), held.target, held.shift⟩

/-- Run the numerical child builder after a graph-to-slot decision. The result includes
the original cut and motif rows surviving the child's writes. -/
theorem finish {K I : Type} [Field K] {k C s u : ℕ} {p : ℕ → ℕ → Code .exact (Registers k)}
    {q : Code .exact s} (S : ShrinkGrid K) (c : Cursor) {n j r out shapes w : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r} (place : (i : I) → ShrinkVertexStep A (B i))
    (idx : S.GuessIndex (NativeDecidingSlots.count n j r) I)
    (children : ∀ i, NativeDecidingSlots.Child N place idx i) (mem : ℕ → ℕ)
    (input : Inputs S c source N shapes mem) (zero : Fin s) (regs : Bool → Fin s → ℕ)
    (isZero : regs false zero = 0) (small : (initial k S c n j r out shapes mem).Bounded w)
    (decides : Runs (C := C) p S c N place idx children shapes w mem) (P : I → (ℕ → ℕ) → Prop) :
    let a := arena n j r out c.base
    let words := fun (i : Fin a.motifs) (col : Fin 8) => mem (c.guesses + i.val * 8 + col.val)
    let decoded := (PayloadCodec.ofIndex idx).read words
    (∀ i m, (∀ b, Fits w (m b)) → Rows (place i) a (children i).term.width N m →
      c.graph.Allocated n (2 ^ j) a.rankBase → c.graph.Holds (place i) m →
      ∃ z, ExecWithin w q ⟨regs (place i).layout, m⟩ z u ∧ P i z.mem ∧
        ∀ b < a.rankBase, z.mem b = m b) →
    ∃ z, ExecWithin w (NativeCheckedLayout.code (p j out) (result k) (layout k) q zero)
        (NativeOrdered.banks (initial k S c n j r out shapes mem)
          (Fin.append (regs false) (regs true))) z
        (time C n j r out decoded.isSome + (if decoded.isSome then u + 4 else 3)) ∧
      z.regs ((result k).castAdd (s + s)) = decoded.isSome.toNat ∧
      (∀ i, decoded = some i → Rows (place i) a (children i).term.width N z.mem ∧ P i z.mem) ∧
      ∀ b < c.base, z.mem b = mem b := by
  intro a words decoded build
  obtain ⟨y, scan, bit, accepted, old⟩ := decides
  have le : c.base ≤ a.rankBase := base_before_rankBase ..
  let Q (i : I) (m : ℕ → ℕ) := (Rows (place i) a (children i).term.width N m ∧ P i m) ∧
    ∀ b < c.base, m b = mem b
  obtain ⟨z, joint, kept, stopped, ok⟩ := NativeCheckedLayout.exec (q := q) (result k) (layout k)
    zero regs isZero scan decoded (fun i => (place i).layout) bit Q (by
      intro i yes
      obtain ⟨rows, picked⟩ := accepted i yes
      have held := holds_other (place i)
        (c.graph.holds_of_agree source input.allocated input.holds old)
      obtain ⟨z, run, payload, frame⟩ := build i y.mem (scan.bounded small).2 rows
        (input.allocated.mono le) held
      exact ⟨picked, z, run, ⟨rows.of_frame frame, payload⟩,
        fun b hb => (frame b (hb.trans_le le)).trans (old b hb)⟩)
  refine ⟨z, joint, (kept _).trans bit, fun i yes => (ok i yes).1, ?_⟩
  cases read : decoded with
  | none => exact fun b hb => (congrFun (stopped read) b).trans (old b hb)
  | some i => exact (ok i read).2

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPieceOffsets
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePieceTable
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBundlePieces

/-!
# Constructing physical motif descriptors directly from a shrinking graph

A fixed native program reads the graph arrays and the old arc widths, builds the ordered
bundle lists, and writes the paired AB and CD descriptors of the selected weighted term.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieceTable

open WordRAM ShrinkVertexStep

/-- The scanning bank uses five public register arguments. -/
def regs (count table wb q dst : ℕ) : Fin 23 → ℕ :=
  ![0, wb, q, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, count, table, dst, 0, 0, 0]

/-- The graph and old widths occupy the initial memory. The remaining registers give only
public geometry and the base addresses of the allocated regions. -/
def initial (k : ℕ) (T : Tables) (n j r base wb : ℕ) (mem : ℕ → ℕ) :
    Data (NativeOrdered.Registers k + 23) :=
  let src := arcCount n j r
  let count := bundleCount n j r
  let table := base + 2 * src + count + 2 * src + src
  NativeOrdered.banks (NativeOrdered.initial k T n j r base mem)
    (regs count table wb (Geometry.quarter (2 ^ j)) (table + src))

/-- The ordered old wires and the A/B offset column written immediately after them. -/
structure PieceImage {K : Type} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) (desc : ℕ) (mem : ℕ → ℕ) : Prop where
  before : arcCount n j r ≤ desc
  ordered : ∀ (v : Fin (bundleCount n j r)) (k : Fin (bundleStride j)),
    mem (desc - arcCount n j r + (v.val * bundleStride j + k.val)) =
      (step.orderedAt v k).val.val
  offsets : ∀ b (i : Fin (3 * Geometry.quarter (2 ^ j))),
    let O := relativeBundleOrder step.geometry
    let a := desc + (bundleNumber n j r b).val * (4 * (3 * Geometry.quarter (2 ^ j))) + 4 * i.val
    mem a = ∑ t : Fin i.val, O.demandAt (step.inputNetwork N).width
      (O.motifOrder (b, ⟨t.val, t.isLt.trans i.isLt⟩)) .ab

/-- Preserve the ordered wires and offsets through a write beyond the descriptor region. -/
theorem PieceImage.congr_prefix {K : Type} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {step : ShrinkVertexStep A B} {N : A.Network K} {desc : ℕ} {mem next : ℕ → ℕ}
    (image : PieceImage step N desc mem)
    (keep : ∀ k < desc + bundleCount n j r * (3 * Geometry.quarter (2 ^ j)) * 4, next k = mem k) :
    PieceImage step N desc next := by
  refine ⟨image.before, ?_, ?_⟩
  · intro v k
    have bound := Nat.mul_le_mul_right (bundleStride j) v.isLt
    rw [Nat.succ_mul, bundle_table_size n j r] at bound
    exact (keep _ (by have := k.isLt; have := image.before; omega)).trans (image.ordered v k)
  · intro b i
    dsimp only
    let v := bundleNumber n j r b
    let p := 3 * Geometry.quarter (2 ^ j)
    have bound := Nat.mul_le_mul_right (4 * p) v.isLt
    rw [Nat.succ_mul] at bound
    have size : bundleCount n j r * (4 * p) = bundleCount n j r * p * 4 := by ring
    rw [size] at bound
    change next (desc + v.val * (4 * p) + 4 * i.val) = _
    have within : desc + v.val * (4 * p) + 4 * i.val < desc + bundleCount n j r * p * 4 := by
      have inner : i.val < p := i.isLt
      omega
    exact (keep _ within).trans (image.offsets b i)

/-- Choosing a child preserves the canonical ordering and descriptors of its numbered parent. -/
theorem PieceImage.of_other {K : Type} {n j r out out' : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {B' : Level (n * 2 ^ tagBits (2 ^ j)) out' r}
    {step : ShrinkVertexStep A B} (other : ShrinkVertexStep A B')
    {N : A.Network K} {desc : ℕ} {mem : ℕ → ℕ}
    (image : PieceImage step N desc mem) : PieceImage other N desc mem := by
  obtain ⟨G, canon, first, output⟩ := step
  obtain ⟨H, same, first', output'⟩ := other
  subst G
  subst H
  exact ⟨image.before, image.ordered, image.offsets⟩

/-- The shared native program produces every selected motif's AB bit offset, AB width,
original CD ordinal, and CD width. Both the original graph and input widths are framed. -/
theorem exists_builder : ∃ (k C : ℕ) (program : Code .exact (NativeOrdered.Registers k + 23)),
    ∀ {K : Type} {n j r out w base wb W : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)
      (N : A.Network K) (mem : ℕ → ℕ),
      let src := arcCount n j r
      let count := bundleCount n j r
      let q := Geometry.quarter (2 ^ j)
      let table := base + 2 * src + count + 2 * src + src
      let dst := table + src
      let O := relativeBundleOrder step.geometry
      (∀ z, Fits w (mem z)) → T.Allocated n (2 ^ j) base → T.Holds step mem →
      wb + src ≤ base →
      (∀ e : Fin src, mem (wb + e.val) = N.width ((arcNumber n _ _).symm e)) →
      (∀ e, N.width e ≤ W) → Fits w (q * W) → Fits w (2 ^ shrinkBits j r) →
      Fits w (dst + count * (4 * (3 * q))) → Fits w (4 * (3 * q)) → Fits w 4 →
      ∃ y, ExecWithin w program (initial k T n j r base wb mem) y
          (C * (src + count + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
            (count * (8 * q + 25 * (3 * q) + 17) + 8)) ∧
        (∀ z < base, y.mem z = mem z) ∧
        (∀ (v : Fin count) (k : Fin (bundleStride j)),
          y.mem (table + (v.val * bundleStride j + k.val)) = (step.orderedAt v k).val.val) ∧
        ∀ b (i : Fin (3 * q)),
          let v := bundleNumber n j r b
          let a := dst + v.val * (4 * (3 * q)) + 4 * i.val
          let demand (h : Fin (3 * q)) :=
            O.demandAt (step.inputNetwork N).width (O.motifOrder (b, h))
          y.mem a = ∑ t : Fin i.val, demand ⟨t.val, t.isLt.trans i.isLt⟩ .ab ∧
            y.mem (a + 1) = demand i .ab ∧
            y.mem (a + 2) = (step.orderedAt v ⟨q + i.val, by
              have := i.isLt; change q + i.val < 4 * q; omega⟩).val.val ∧
            y.mem (a + 3) = demand i .cd := by
  obtain ⟨k, C, order, build⟩ := NativeOrdered.exists_builder
  refine ⟨k, C, NativeOrdered.followedBy order code, ?_⟩
  intro K n j r out w base wb W A B T step N mem src count q table dst O hm alloc graph
    low widths bounded fit span room stride four
  have layout : count * (4 * q) = src := bundle_table_size n j r
  have baseLe : base ≤ dst := by dsimp only [dst, table]; omega
  have countLe : count ≤ dst := by dsimp only [dst, table]; omega
  have before := room.of_le (Nat.le_add_right dst _)
  obtain ⟨z, sorted, old, lists⟩ := build T step mem hm alloc graph span before
  let x : Data 23 := ⟨regs count table wb q dst, z.mem⟩
  have stored (v : Fin count) (a : Fin (bundleStride j)) :
      x.mem (table + (v.val * (4 * q) + a.val)) = (step.orderedAt v a).val.val := lists v a
  have inputs (e : Fin src) : x.mem (wb + e.val) = N.width ((arcNumber n _ _).symm e) :=
    (old _ (by have := e.isLt; omega)).trans (widths e)
  have raw (v : Fin count) (h : ℕ) (hh : h < 4 * q) :
      x.mem (table + v.val * (4 * q) + h) < src := by
    rw [Nat.add_assoc, stored v ⟨h, hh⟩]
    exact Fin.isLt _
  have mass (v : Fin count) : Fits w (heavyWidth x.mem wb (table + v.val * (4 * q)) q) := by
    apply fit.of_le
    calc
      _ ≤ ∑ _ : Fin q, W := Finset.sum_le_sum fun i _ => by
        let u : Fin src := ⟨_, raw v i.val (by have := i.isLt; omega)⟩
        exact (inputs u).trans_le (bounded _)
      _ = _ := by simp
  obtain ⟨s, run, words, frame⟩ := exec (count := count) (wb := wb) (q := q)
    (table := table) (dst := dst) x (ls := rfl) (ws := rfl) (nr := rfl)
    (out := rfl) (size := rfl) raw (by rw [layout]) (low.trans baseLe) room (before.of_le countLe)
    stride four mass
  obtain ⟨y, both, same⟩ := NativeOrdered.followedBy_exec sorted run
  refine ⟨y, both, fun h hh => (congrFun same _).trans
    ((frame _ (.inl (hh.trans_le baseLe))).trans (old _ hh)), ?_, ?_⟩
  · intro v k
    have room := Nat.mul_le_mul_right (bundleStride j) v.isLt
    rw [Nat.succ_mul, bundle_table_size n j r] at room
    have beforeTable : table + (v.val * bundleStride j + k.val) < dst := by
      have := k.isLt
      unfold dst
      omega
    exact (congrFun same _).trans ((frame _ (.inl beforeTable)).trans (lists v k))
  · intro b i v a demand
    have physical := step.demandWidths_read N b x.mem table wb (stored v) inputs
    have val (c : Fin 4) := (congrFun same _).trans (words v i c)
    refine ⟨(val 0).trans ((pieceStart_eq_sum _ _ i).trans ?_), (val 1).trans (physical i).1.symm,
      (val 2).trans ?_, (val 3).trans (physical i).2.symm⟩
    · exact Finset.sum_congr rfl fun t _ => (physical ⟨t.val, t.isLt.trans i.isLt⟩).1.symm
    · change x.mem (table + v.val * (4 * q) + (q + i.val)) = _
      rw [Nat.add_assoc]
      exact stored v ⟨q + i.val, by have := i.isLt; change q + i.val < 4 * q; omega⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieceTable
